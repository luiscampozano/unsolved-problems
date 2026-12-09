"""F15: variabilidad entre años del clima que usa la ISO 9223 (TOW, HR y T medias),
2015-2024, por región, con ERA5 (sin corrección; la corrección de la sierra es un
desplazamiento casi constante y no cambia la variación entre años).
Pregunta: ¿una medición de un solo año (como las de MICAT o Puerto López) es
representativa?
Salida: results/f15/variabilidad_anual.csv
"""
import sys, os, glob
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
import pandas as pd
from era5_ncar import LAT, LON
from geo import mascara_ecuador, region
from iso9223 import r_acero, r_zinc

AQUI = os.path.dirname(__file__)
R = os.path.join(AQUI, "..", "results")
inv = np.load(os.path.join(AQUI, "..", "data", "era5_invariantes.npz"))
m, _ = mascara_ecuador(LAT, LON)
reg = np.array([[region(LAT[i], LON[j], inv["z_m"][i, j]) for j in range(LON.size)] for i in range(LAT.size)])
filas = []
for y in range(2015, 2025):
    n = w = sT = sH = 0
    for f in sorted(glob.glob(os.path.join(R, "era5_mensual", f"{y}*.npz"))):
        z = np.load(f); n = n + z["n"]; w = w + z["tow"]; sT = sT + z["sumT"]; sH = sH + z["sumRH"]
    tow, T, H = w / n * 8760, sT / n, sH / n
    for rg in ("Costa", "Sierra", "Oriente"):
        k = m & (reg == rg)
        # pérdida FDR con fondo Pd=1,5 y Sd=2 en la mediana regional de T y HR
        filas.append(dict(anio=y, region=rg, TOW_mediana=np.median(tow[k]), HR_mediana=np.median(H[k]), T_mediana=np.median(T[k]),
                          acero_FDR=r_acero(np.median(T[k]), np.median(H[k]), 1.5, 2.0),
                          zinc_FDR=r_zinc(np.median(T[k]), np.median(H[k]), 1.5, 2.0)))
o = pd.DataFrame(filas)
os.makedirs(os.path.join(R, "f15"), exist_ok=True)
o.to_csv(os.path.join(R, "f15", "variabilidad_anual.csv"), index=False, float_format="%.4g")
pd.set_option("display.width", 200)
print(o.pivot(index="anio", columns="region", values="TOW_mediana").round(0).to_string())
print(o.pivot(index="anio", columns="region", values="HR_mediana").round(1).to_string())
cv = o.groupby("region").agg(TOW_cv=("TOW_mediana", lambda s: s.std() / s.mean()), acero_cv=("acero_FDR", lambda s: s.std() / s.mean()),
                             acero_min=("acero_FDR", "min"), acero_max=("acero_FDR", "max"))
print(cv.round(3).to_string())
