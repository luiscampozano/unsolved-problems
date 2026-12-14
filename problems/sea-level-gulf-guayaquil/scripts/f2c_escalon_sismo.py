"""F2c — Descriptivo (no pre-registrado como prueba): escalón en (altimetría − mareógrafo) en La Libertad
alrededor del sismo de Pedernales (16-abr-2016). Media de 12 y 24 meses antes y después (sin el mes del sismo).
Uso: python scripts/f2c_escalon_sismo.py   Salida: results/f2c_escalon_sismo.csv
"""
import pathlib
import numpy as np, pandas as pd
R = pathlib.Path(__file__).resolve().parents[1]
S = pd.read_csv(R / "results" / "f2b_series_mensuales.csv", index_col=0)
S.index = pd.PeriodIndex(S.index, freq="M")
filas = []
for col in ("La Libertad|sla_m", "La Libertad|sla_media_1grado_m", "Santa Cruz|sla_m"):
    d = S[col].dropna()
    for n in (12, 24):
        antes = d[(d.index >= pd.Period("2016-03", "M") - (n - 1)) & (d.index <= pd.Period("2016-03", "M"))]
        desp = d[(d.index >= pd.Period("2016-05", "M")) & (d.index <= pd.Period("2016-05", "M") + (n - 1))]
        paso = desp.mean() - antes.mean()
        se = np.sqrt(antes.var() / len(antes) + desp.var() / len(desp))
        filas.append(dict(serie=col, meses_cada_lado=n, escalon_mm=round(paso, 1), error_estandar_mm=round(se, 1),
                          n_antes=len(antes), n_despues=len(desp)))
T = pd.DataFrame(filas); T.to_csv(R / "results" / "f2c_escalon_sismo.csv", index=False); print(T.to_string(index=False))
