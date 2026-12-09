"""F7e: ¿se puede corregir la HR de ERA5 con las estaciones? Validación
dejando fuera la celda de la estación objetivo (todas las estaciones que comparten
su celda ERA5 se quitan juntas).

Sesgo por estación = HR ERA5 - HR ISD a las mismas horas (de F7b), meses con
>= 100 observaciones, estaciones con >= 1000 observaciones.
Excluidas [SUPUESTO]: GENERAL RIVADENEIRA (coordenadas del catálogo dudosas, ver
F7d) y LIMONCOCHA (sesgo de T de +9,9 °C: dato de estación sospechoso).
Modelos para predecir el sesgo en un sitio sin estación:
  M0 sin corrección (sesgo 0);
  M1 mediana de la región (otras celdas);
  M2 recta sesgo ~ a + b*(z_celda - z_estación) con todas las otras estaciones;
  M3 mediana de la región + recta en dz dentro de la región si hay >= 6 estaciones.
Salidas: results/f7e/sesgo_loo.csv, results/f7e/resumen_modelos.csv
"""
import sys, os, glob
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
import pandas as pd
from geo import region

AQUI = os.path.dirname(__file__)
x = pd.concat([pd.read_csv(f, dtype={"usaf": str, "wban": str}) for f in sorted(glob.glob(os.path.join(AQUI, "..", "results", "f7", "[12]*.csv")))])
x = x[x.n >= 100]
e = x.groupby(["usaf", "wban", "nombre", "lat", "lon", "elev", "era5_lat", "era5_lon", "era5_z", "era5_lsm"]).agg(
    n=("n", "sum"), a=("sumHR_isd", "sum"), b=("sumHR_era5", "sum"), ta=("sumT_isd", "sum"), tb=("sumT_era5", "sum")).reset_index()
e = e[e.n >= 1000].copy()
e["HR_isd"] = e.a / e.n; e["HR_era5"] = e.b / e.n
e["sesgo"] = e.HR_era5 - e.HR_isd
e["sesgo_T"] = (e.tb - e.ta) / e.n
e["dz"] = e.era5_z - e.elev
e["region"] = [region(la, lo, z) for la, lo, z in zip(e.lat, e.lon, e.elev)]
e["celda"] = e.era5_lat.round(2).astype(str) + "," + e.era5_lon.round(2).astype(str)
e = e[~e.nombre.isin(["GENERAL RIVADENEIRA", "LIMONCOCHA"])].reset_index(drop=True)

def ajuste(df):
    if len(df) < 3:
        return 0.0, 0.0
    b, a = np.polyfit(df.dz, df.sesgo, 1)
    return a, b

pred = {k: [] for k in ("M0", "M1", "M2", "M3")}
for k, r in e.iterrows():
    otros = e[e.celda != r.celda]
    misma = otros[otros.region == r.region]
    pred["M0"].append(0.0)
    pred["M1"].append(misma.sesgo.median() if len(misma) else otros.sesgo.median())
    a, b = ajuste(otros); pred["M2"].append(a + b * r.dz)
    if len(misma) >= 6:
        a, b = ajuste(misma); pred["M3"].append(a + b * r.dz)
    else:
        pred["M3"].append(pred["M1"][-1])
for m, v in pred.items():
    e[f"pred_{m}"] = v
    e[f"err_{m}"] = e.sesgo - e[f"pred_{m}"]
os.makedirs(os.path.join(AQUI, "..", "results", "f7e"), exist_ok=True)
e.drop(columns=["a", "b", "ta", "tb"]).to_csv(os.path.join(AQUI, "..", "results", "f7e", "sesgo_loo.csv"), index=False, float_format="%.4g")
filas = []
for reg in ["Todas"] + sorted(e.region.unique()):
    s = e if reg == "Todas" else e[e.region == reg]
    for m in pred:
        err = s[f"err_{m}"]
        filas.append(dict(region=reg, modelo=m, estaciones=len(s), MAE=err.abs().mean(), mediana_abs=err.abs().median(),
                          sesgo_residual_medio=err.mean(), max_abs=err.abs().max()))
res = pd.DataFrame(filas)
res.to_csv(os.path.join(AQUI, "..", "results", "f7e", "resumen_modelos.csv"), index=False, float_format="%.3g")
pd.set_option("display.width", 220)
print(e[["nombre", "region", "elev", "dz", "sesgo", "sesgo_T", "pred_M1", "pred_M2", "pred_M3"]].round(2).to_string(index=False))
print(res.round(2).to_string(index=False))
print("recta global (todas las estaciones): a=%.2f b=%.4f por m" % ajuste(e))
