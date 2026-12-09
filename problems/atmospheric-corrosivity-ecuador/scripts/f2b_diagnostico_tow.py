"""F2b: ¿por qué ERA5 da más horas mojadas que lo medido en la costa seca?
Para las celdas ERA5 usadas en la prueba B (estaciones MICAT), en 4 meses de
1993 (ene, abr, jul, oct), se calcula: HR media, fracción de horas con HR>80 %,
y la amplitud diaria media de HR y de T (máx - mín de cada día, promedio).
Hipótesis [HIPÓTESIS]: la celda de 0,25° (mezcla de mar y tierra) suaviza el
ciclo diario, de modo que con la misma HR media pasa más horas sobre 80 %.
Salida: results/f2/diagnostico_tow_1993.csv
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
import pandas as pd
from era5_ncar import leer_mes
from iso9223 import rh_magnus

AQUI = os.path.dirname(__file__)
v = pd.read_csv(os.path.join(AQUI, "..", "results", "f3", "validacion_micat.csv"))
lat0, lon0 = 2.0, -92.0
idx = [(int(round((lat0 - r.era5_lat) / 0.25)), int(round((r.era5_lon - lon0) / 0.25))) for _, r in v.iterrows()]
acc = {e: {"rh": [], "T": []} for e in v.estacion}
for m in (1, 4, 7, 10):
    T = leer_mes("2t", 1993, m); Td = leer_mes("2d", 1993, m)
    RH = np.minimum(rh_magnus(T, Td), 100)
    for e, (i, j) in zip(v.estacion, idx):
        acc[e]["rh"].append(RH[:, i, j]); acc[e]["T"].append(T[:, i, j] - 273.15)
    print("mes", m, flush=True)
filas = []
for e, (i, j) in zip(v.estacion, idx):
    rh = np.concatenate(acc[e]["rh"]); t = np.concatenate(acc[e]["T"])
    # ERA5 está en UTC; los días se cortan en UTC (la amplitud diaria no depende del corte)
    nd = rh.size // 24
    filas.append(dict(estacion=e, HR_media=rh.mean(), frac_horas_HR_mayor_80=(rh > 80).mean(),
                      amplitud_diaria_HR=np.ptp(rh[:nd*24].reshape(nd, 24), axis=1).mean(),
                      amplitud_diaria_T=np.ptp(t[:nd*24].reshape(nd, 24), axis=1).mean()))
o = pd.DataFrame(filas)
o.to_csv(os.path.join(AQUI, "..", "results", "f2", "diagnostico_tow_1993.csv"), index=False, float_format="%.3g")
print(o.round(2).to_string(index=False))
