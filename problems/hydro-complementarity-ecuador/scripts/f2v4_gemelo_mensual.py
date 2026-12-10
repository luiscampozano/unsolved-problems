"""F2 v4 — gemelo MENSUAL (pre-registrado en el diario). Ver diario para reglas.
Salida: results/f2v4_gemelo_mensual.csv
"""
from pathlib import Path
import calendar
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]
R = BASE / "results"
q = pd.read_csv(R / "caudal_mensual_maestra.csv")
em = pd.read_csv(R / "cenace_energia_mensual.csv")
un = pd.read_csv(R / "cenace_energia_un_mensual.csv")
cot = pd.read_csv(R / "cenace_cotas_mensual.csv")

# energía mensual
ag = em[em.central == "Agoyán"][["anio", "mes", "gwh"]].assign(central="Agoyán")
pa = em[em.central.isin(["Mazar", "Paute", "Sopladora"])].groupby(["anio", "mes"])
pa = pa.gwh.sum()[pa.central.nunique() == 3].reset_index().assign(central="Complejo Paute")
pu = un[un.unidad == "Hidropaute"][["anio", "mes", "gwh"]].assign(central="Complejo Paute")
E = pd.concat([ag, pa, pu]).drop_duplicates(["central", "anio", "mes"])

# volumen de Mazar (supuestos S1–S2 de v02)
b = pd.read_excel(BASE / "data/raw/zenodo_revub/data_bathymetry.xlsx", sheet_name="Mazar", header=None).to_numpy(float)
V, h = b[:, 0], b[:, 2]; o = np.argsort(h); base = 2153.0 - h.max()
cm = cot[cot.embalse == "Mazar"].set_index(["anio", "mes"]).cota_msnm.sort_index()
vol = pd.Series(np.interp(cm.values - base, h[o], V[o]), index=cm.index)
prev = vol.copy(); prev.index = [(a + (m == 12), m % 12 + 1) for a, m in vol.index]
dV = (vol - prev.reindex(vol.index))          # m3 en el mes (fin de mes − fin del mes anterior)

MOD = {"Agoyán": ("Agoyán", 116.2, False), "Complejo Paute": ("Paute natural", 200.0, True)}
filas = []
for c, (serie, qt, emb) in MOD.items():
    s = q[q.central == serie].set_index(["anio", "mes"]).q_m3s
    e = E[E.central == c].set_index(["anio", "mes"]).gwh
    idx = e.index.intersection(s.index)
    rows = []
    for a, m in idx:
        hrs = 24 * calendar.monthrange(a, m)[1]
        qin = s[(a, m)]
        if emb:
            if (a, m) not in dV.index or np.isnan(dV.get((a, m), np.nan)):
                continue
            qin = qin - dV[(a, m)] / (hrs * 3600)
        rows.append((a, m, e[(a, m)], min(max(qin, 0), qt) * hrs))
    d = pd.DataFrame(rows, columns=["anio", "mes", "gwh_cenace", "x"])
    if d.empty:
        print(c, "sin meses utilizables"); continue
    a0 = d.anio.min()
    coef = d[d.anio == a0].gwh_cenace.sum() / d[d.anio == a0].x.sum()
    d["gwh_modelo"] = coef * d.x
    d["uso"] = np.where(d.anio == a0, "cal", "val")
    d["central"] = c
    filas.append(d)
out = pd.concat(filas)
out["error_pct"] = 100 * (out.gwh_modelo / out.gwh_cenace - 1)
out.to_csv(R / "f2v4_gemelo_mensual.csv", index=False, float_format="%.2f")
for (c, u), g in out.groupby(["central", "uso"]):
    anual = g.groupby("anio")[["gwh_cenace", "gwh_modelo"]].sum()
    ea = (100 * (anual.gwh_modelo / anual.gwh_cenace - 1)).round(1).to_dict()
    print(f"{c:15s} {u}: meses={len(g):2d}  error mensual mediano={g.error_pct.abs().median():5.1f} %  anual={ea}")
