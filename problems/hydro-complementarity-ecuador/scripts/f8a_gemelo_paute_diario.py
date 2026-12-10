"""F8a-2 (pre-registrado en el diario): gemelo diario del Complejo Paute, flota actual,
E_mes = k · Σ_días min(Q, Qc)·24 con tope efectivo Qc.
Salidas: results/f8a_validacion.csv, results/f8a_paute_flota_actual_mensual.csv
"""
import json
from pathlib import Path
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]
R = BASE / "results"
f = []
for p in sorted((BASE / "data/raw/celec_sur").glob("dia_24811_*.json")):
    for it in json.loads(p.read_text()).get("items", []):
        if it.get("valueedit") is not None:
            f.append(((pd.Timestamp(it["loctimestamp"]) - pd.Timedelta(hours=5)).normalize(), float(it["valueedit"])))
q = pd.DataFrame(f, columns=["fecha", "q"]).drop_duplicates("fecha").set_index("fecha").q.sort_index()
q = q.clip(lower=0)
X = pd.DataFrame({"x1": q.clip(upper=200) * 24 / 1000, "x2": q.clip(upper=150) * 24 / 1000})   # (m3/s·h)/1000
X["anio"], X["mes"] = X.index.year, X.index.month
M = X.groupby(["anio", "mes"]).agg(x1=("x1", "sum"), x2=("x2", "sum"), dias=("x1", "size"))
em = pd.read_csv(R / "celec_energia_mensual.csv"); em = em[em.dias >= 28]
pa = em[em.central.isin(["Mazar", "Paute", "Sopladora"])].groupby(["anio", "mes"])
E = pa.gwh.sum()[pa.central.nunique() == 3].rename("gwh")
d = pd.concat([M, E], axis=1).dropna(); d = d[d.dias >= 28]
yr = d.index.get_level_values(0)
cal = d[(yr >= 2017) & (yr <= 2021)]
# F8a-2 (diario): un solo término con tope EFECTIVO Qc (grilla) y k por mínimos cuadrados, solo con 2017–2021
dias = q.to_frame("q"); dias["anio"], dias["mes"] = dias.index.year, dias.index.month
mejor = None
for qc in range(80, 221, 5):
    xm = (dias.q.clip(upper=qc) * 24 / 1000).groupby([dias.anio, dias.mes]).sum().rename("x")
    dd = pd.concat([xm, d.gwh], axis=1).dropna()
    c = dd[(dd.index.get_level_values(0) >= 2017) & (dd.index.get_level_values(0) <= 2021)]
    k = (c.x * c.gwh).sum() / (c.x ** 2).sum()
    sse = ((k * c.x - c.gwh) ** 2).sum()
    if mejor is None or sse < mejor[0]:
        mejor = (sse, qc, k)
_, QC, K = mejor
xm = (dias.q.clip(upper=QC) * 24 / 1000).groupby([dias.anio, dias.mes]).sum()
d["gwh_modelo"] = K * xm.reindex(d.index)
a, b = K, QC
d["uso"] = np.where(yr <= 2021, "cal", "val"); d.loc[yr < 2017, "uso"] = "fuera"
d["error_pct"] = 100 * (d.gwh_modelo / d.gwh - 1)
d.to_csv(R / "f8a_validacion.csv", float_format="%.3f")
print(f"k = {a:.4f} GWh por (1000 m3/s·h)   Qc (tope efectivo) = {b} m3/s")
for u in ["cal", "val"]:
    g = d[d.uso == u]
    an = g.groupby(level=0)[["gwh", "gwh_modelo"]].sum(); n = g.groupby(level=0).size()
    ea = {y: round(100 * (r.gwh_modelo / r.gwh - 1), 1) for y, r in an.iterrows() if n[y] == 12}
    print(f"{u}: meses={len(g)} error mensual mediano={g.error_pct.abs().median():.1f} %  anual={ea}")
# simulación con la flota actual
M["gwh_flota_actual"] = K * xm.reindex(M.index)
M = M[M.dias >= 28]
M.to_csv(R / "f8a_paute_flota_actual_mensual.csv", float_format="%.3f")
an = M.groupby(level=0).agg(gwh=("gwh_flota_actual", "sum"), meses=("dias", "size"))
print((an[an.meses == 12].gwh).round(0).to_dict())
