"""F1a — Caudales mensuales de 6 centrales a partir de los insumos públicos de
Sterl et al. (2026) en Zenodo (10.5281/zenodo.18268875, CC-BY 4.0).

El archivo data_inflow.xlsx trae series horarias (8784 filas = año bisiesto,
el último día se ignora en años normales) con 14 columnas = años 2011..2024,
y el caudal es constante dentro de cada mes. Aquí se reduce a un valor por mes.
Valor 0 en todo el año = central todavía no operativa → se guarda como vacío.

Salida: results/revub_caudal_mensual.csv  (central, anio, mes, q_m3s)
"""
from pathlib import Path
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]
F = BASE / "data/raw/zenodo_revub/data_inflow.xlsx"
OUT = BASE / "results/revub_caudal_mensual.csv"

# horas de inicio de cada mes en un año bisiesto (8784 h)
dias = [31, 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
ini = np.cumsum([0] + [24 * d for d in dias])[:-1]

filas = []
for hoja in pd.ExcelFile(F).sheet_names:
    d = pd.read_excel(F, sheet_name=hoja, header=None).to_numpy(float)
    for c in range(d.shape[1]):
        anio = 2011 + c
        col = d[:, c]
        for m in range(12):
            bloque = col[ini[m]: ini[m] + 24 * 28]   # 28 días: común a todos los años
            q = float(np.mean(bloque))
            assert np.allclose(bloque, bloque[0]), (hoja, anio, m)  # constante dentro del mes
            filas.append((hoja, anio, m + 1, q))
df = pd.DataFrame(filas, columns=["central", "anio", "mes", "q_m3s"])
cero = df.groupby(["central", "anio"])["q_m3s"].transform("sum") == 0
df.loc[cero, "q_m3s"] = np.nan
OUT.parent.mkdir(exist_ok=True)
df.to_csv(OUT, index=False, float_format="%.3f")
print(df.groupby("central")["q_m3s"].agg(["count", "mean"]).round(1))
