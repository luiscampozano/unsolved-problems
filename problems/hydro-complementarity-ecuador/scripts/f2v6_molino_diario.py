"""F2 v6 (pre-registrado en el diario): Paute-Molino con tope de turbinas DIARIO.
E_mes = c · Σ_días min(Q_día, 200 m3/s) · 24 h ; Q_día = caudal CELEC punto 24811.
Calibración 2011–2019; validación 2020–2025. Criterio: mensual < 10 %, anual < 5 %.
Salida: results/f2v6_molino.csv
"""
import json
from pathlib import Path
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]
R = BASE / "results"
QMAX = 200.0
filas = []
for f in sorted((BASE / "data/raw/celec_sur").glob("dia_24811_*.json")):
    for it in json.loads(f.read_text()).get("items", []):
        if it.get("valueedit") is not None:
            filas.append(((pd.Timestamp(it["loctimestamp"]) - pd.Timedelta(hours=5)).date(), float(it["valueedit"])))
q = pd.DataFrame(filas, columns=["fecha", "q"]).drop_duplicates("fecha")
q["fecha"] = pd.to_datetime(q.fecha); q["anio"] = q.fecha.dt.year; q["mes"] = q.fecha.dt.month
q["x_tope_diario"] = q.q.clip(upper=QMAX) * 24
q["x_sin_tope"] = q.q * 24
X = q.groupby(["anio", "mes"]).agg(x_d=("x_tope_diario", "sum"), x_0=("x_sin_tope", "sum"), dias=("q", "size"))
em = pd.read_csv(R / "celec_energia_mensual.csv")
E = em[(em.central == "Paute") & (em.dias >= 28)].set_index(["anio", "mes"]).gwh
d = pd.concat([X, E.rename("gwh")], axis=1).dropna(); d = d[d.dias >= 28]
yr = d.index.get_level_values(0)
out = []
for col, nombre in [("x_d", "tope diario"), ("x_0", "sin tope (referencia)")]:
    c = d.loc[yr <= 2019, "gwh"].sum() / d.loc[yr <= 2019, col].sum()
    p = d[col] * c
    e = 100 * (p / d.gwh - 1)
    an = pd.concat([p, d.gwh], axis=1).groupby(level=0).sum(); ea = 100 * (an.iloc[:, 0] / an.gwh - 1)
    print(f"{nombre}: mensual mediano |err| cal={e[yr <= 2019].abs().median():.1f} %  val={e[yr >= 2020].abs().median():.1f} %")
    print("   anual:", ea.round(1).to_dict())
    out.append(pd.DataFrame({"modelo": nombre, "gwh_celec": d.gwh, "gwh_modelo": p, "error_pct": e}))
pd.concat(out).to_csv(R / "f2v6_molino.csv", float_format="%.3f")
