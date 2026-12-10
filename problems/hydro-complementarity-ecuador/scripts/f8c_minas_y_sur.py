"""F8c — Gemelo diario de Minas San Francisco (Pacífico sur) con el mismo método
que F8a-2 (E_mes = k·Σ min(Q_día, Qc)·24; Qc por grilla 10–60 m3/s; k por
mínimos cuadrados), con el caudal diario CELEC del punto 650538 y la energía
CELEC. Calibración 2019–2021; validación 2022–2025.
Luego: ¿la energía de Minas compensa el déficit de Paute mes a mes? (correlación
de anomalías mensuales de energía, flota actual, y fracción del déficit de Paute
cubierta por el excedente de Minas en los meses de déficit.)
Salidas: results/f8c_minas.csv, results/f8c_compensacion_energia.csv
"""
import json
from pathlib import Path
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]
R = BASE / "results"
f = []
for p in sorted((BASE / "data/raw/celec_sur").glob("dia_650538_*.json")):
    for it in json.loads(p.read_text()).get("items", []):
        if it.get("valueedit") is not None:
            f.append(((pd.Timestamp(it["loctimestamp"]) - pd.Timedelta(hours=5)).normalize(), float(it["valueedit"])))
q = pd.DataFrame(f, columns=["fecha", "q"]).drop_duplicates("fecha").set_index("fecha").q.sort_index().clip(lower=0)
dias = q.to_frame("q"); dias["anio"], dias["mes"] = dias.index.year, dias.index.month
nd = dias.groupby(["anio", "mes"]).size()
em = pd.read_csv(R / "celec_energia_mensual.csv"); em = em[(em.central == "Minas San Francisco") & (em.dias >= 28)]
E = em.set_index(["anio", "mes"]).gwh
mejor = None
for qc in range(10, 61, 2):
    x = (dias.q.clip(upper=qc) * 24 / 1000).groupby([dias.anio, dias.mes]).sum()
    dd = pd.concat([x.rename("x"), E.rename("gwh"), nd.rename("n")], axis=1).dropna(); dd = dd[dd.n >= 28]
    c = dd[dd.index.get_level_values(0) <= 2021]
    k = (c.x * c.gwh).sum() / (c.x ** 2).sum(); sse = ((k * c.x - c.gwh) ** 2).sum()
    if mejor is None or sse < mejor[0]:
        mejor = (sse, qc, k, dd)
_, QC, K, dd = mejor
dd["gwh_modelo"] = K * dd.x; dd["error_pct"] = 100 * (dd.gwh_modelo / dd.gwh - 1)
yr = dd.index.get_level_values(0)
for u, m in [("cal", yr <= 2021), ("val", yr >= 2022)]:
    g = dd[m]; an = g.groupby(level=0)[["gwh", "gwh_modelo"]].sum(); n = g.groupby(level=0).size()
    print(f"Minas {u}: Qc={QC} k={K:.3f} meses={len(g)} mensual={g.error_pct.abs().median():.1f} %  anual=",
          {y: round(100 * (r.gwh_modelo / r.gwh - 1), 1) for y, r in an.iterrows() if n[y] == 12})
dd.to_csv(R / "f8c_minas.csv", float_format="%.3f")
# compensación en energía (meses con ambos gemelos)
xm = (dias.q.clip(upper=QC) * 24 / 1000).groupby([dias.anio, dias.mes]).sum() * K
pm = pd.read_csv(R / "f8a_paute_flota_actual_mensual.csv").set_index(["anio", "mes"]).gwh_flota_actual
j = pd.concat([pm.rename("paute"), xm.rename("minas"), nd.rename("n")], axis=1).dropna(); j = j[j.n >= 28]
for c in ["paute", "minas"]:
    j[c + "_anom"] = j[c] - j.groupby(level=1)[c].transform("median")
r = np.corrcoef(j.paute_anom, j.minas_anom)[0, 1]
def_p = (-j.paute_anom).clip(lower=0); sob_m = j.minas_anom.clip(lower=0)
m = def_p > 0
fc = (sob_m[m].sum() / def_p[m].sum())
j.to_csv(R / "f8c_compensacion_energia.csv", float_format="%.3f")
print(f"\nPaute × Minas (energía, flota actual, {j.index.get_level_values(0).min()}–{j.index.get_level_values(0).max()}, {len(j)} meses):"
      f" r de anomalías = {r:.2f}; en los meses de déficit de Paute, el excedente de Minas cubre {100*fc:.1f} % del déficit")
y24 = j.loc[2024]
print("2024: déficit Paute =", round(def_p.loc[2024].sum()), "GWh; excedente Minas =", round(sob_m.loc[2024].sum()), "GWh")
