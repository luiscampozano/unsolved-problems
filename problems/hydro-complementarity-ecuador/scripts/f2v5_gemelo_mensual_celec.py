"""F2 v5 (pre-registrado en el diario): gemelo MENSUAL con energía de CELEC Sur.
Salida: results/f2v5_gemelo_mensual.csv
"""
from pathlib import Path
import calendar
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]
R = BASE / "results"
q = pd.read_csv(R / "caudal_mensual_maestra.csv")
em = pd.read_csv(R / "celec_energia_mensual.csv"); em = em[em.dias >= 28]
cot = pd.read_csv(R / "cenace_cotas_mensual.csv")
pa = em[em.central.isin(["Mazar", "Paute", "Sopladora"])].groupby(["anio", "mes"])
pa = pa.gwh.sum()[pa.central.nunique() == 3].reset_index().assign(central="Complejo Paute")
ms = em[em.central == "Minas San Francisco"][["anio", "mes", "gwh"]].assign(central="Minas San Francisco")
E = pd.concat([pa, ms])
b = pd.read_excel(BASE / "data/raw/zenodo_revub/data_bathymetry.xlsx", sheet_name="Mazar", header=None).to_numpy(float)
V, h = b[:, 0], b[:, 2]; o = np.argsort(h); base = 2153.0 - h.max()
cm = cot[cot.embalse == "Mazar"].set_index(["anio", "mes"]).cota_msnm.sort_index()
vol = pd.Series(np.interp(cm.values - base, h[o], V[o]), index=cm.index)
prev = vol.copy(); prev.index = [(a + (m == 12), m % 12 + 1) for a, m in vol.index]
dV = vol - prev.reindex(vol.index)
MOD = {"Complejo Paute": ("Paute natural", 200.0, True), "Minas San Francisco": ("Minas San Francisco", 48.26, False)}
out = []
for c, (serie, qt, emb) in MOD.items():
    s = q[q.central == serie].set_index(["anio", "mes"]).q_m3s
    e = E[E.central == c].set_index(["anio", "mes"]).gwh
    rows = []
    for a, m in e.index.intersection(s.index):
        hrs = 24 * calendar.monthrange(a, m)[1]; qin = s[(a, m)]
        if emb:
            if np.isnan(dV.get((a, m), np.nan)):
                continue
            qin = qin - dV[(a, m)] / (hrs * 3600)
        rows.append((c, a, m, e[(a, m)], min(max(qin, 0), qt) * hrs))
    d = pd.DataFrame(rows, columns=["central", "anio", "mes", "gwh_celec", "x"])
    cal = d[d.anio <= 2021]
    if cal.empty:
        print(c, "sin calibración"); continue
    coef = cal.gwh_celec.sum() / cal.x.sum()
    d["gwh_modelo"] = coef * d.x; d["uso"] = np.where(d.anio <= 2021, "cal", "val")
    out.append(d)
out = pd.concat(out); out["error_pct"] = 100 * (out.gwh_modelo / out.gwh_celec - 1)
out.to_csv(R / "f2v5_gemelo_mensual.csv", index=False, float_format="%.2f")
for (c, u), g in out.groupby(["central", "uso"]):
    an = g.groupby("anio")[["gwh_celec", "gwh_modelo"]].sum(); n = g.groupby("anio").size()
    ea = {a: round(100 * (r.gwh_modelo / r.gwh_celec - 1), 1) for a, r in an.iterrows() if n[a] == 12}
    print(f"{c:20s} {u}: meses={len(g):3d} error mensual mediano={g.error_pct.abs().median():5.1f} % | anual (años completos)={ea}")
