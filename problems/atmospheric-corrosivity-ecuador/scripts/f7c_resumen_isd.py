"""F7c: resumen de ERA5 vs NOAA ISD-Lite (mismas horas), por estación.
Criterios [SUPUESTO]:
  - "año horario" (sirve para estimar TOW): >= 70 % de las horas del año con
    dato válido y >= 10 meses con dato;
  - para sesgo de HR y T se usan todos los meses con >= 100 observaciones.
TOW estimado = fracción de horas mojadas x 8760.
Región [SUPUESTO]: regla común de src/geo.py (Galápagos lon < -85; sierra elev >= 1200 m;
costa u oriente según el eje andino aproximado).
Salidas: results/f7/resumen_estaciones.csv, results/f7/resumen_regiones.csv,
results/f7/micat_1993_1994_isd.csv
"""
import sys, os, glob
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
import pandas as pd

AQUI = os.path.dirname(__file__)
D = os.path.join(AQUI, "..", "results", "f7")
x = pd.concat([pd.read_csv(f, dtype={"usaf": str, "wban": str}) for f in sorted(glob.glob(os.path.join(D, "1*.csv")) + glob.glob(os.path.join(D, "2*.csv")))])
from geo import region
x["region"] = [region(a, b, c) for a, b, c in zip(x.lat, x.lon, x.elev)]
x["periodo"] = np.where(x.anio <= 1994, "1993-1994", "2015-2024")

# años horarios
g = x.groupby(["usaf", "wban", "nombre", "anio"]).agg(n=("n", "sum"), meses=("mes", "nunique"), horas=("horas_mes", "sum"),
                                                     moj_isd=("moj_isd", "sum"), moj_era5=("moj_era5", "sum")).reset_index()
g["cobertura"] = g.n / g.horas
ah = g[(g.cobertura >= 0.7) & (g.meses >= 10)].copy()
ah["TOW_isd"] = ah.moj_isd / ah.n * 8760
ah["TOW_era5"] = ah.moj_era5 / ah.n * 8760

# sesgos por estación (meses con >= 100 obs)
m = x[x.n >= 100]
e = m.groupby(["usaf", "wban", "nombre", "lat", "lon", "elev", "region", "era5_lsm", "era5_z"]).agg(
    n=("n", "sum"), sumHR_isd=("sumHR_isd", "sum"), sumHR_era5=("sumHR_era5", "sum"),
    sumT_isd=("sumT_isd", "sum"), sumT_era5=("sumT_era5", "sum"),
    moj_isd=("moj_isd", "sum"), moj_era5=("moj_era5", "sum")).reset_index()
e["HR_isd"] = e.sumHR_isd / e.n; e["HR_era5"] = e.sumHR_era5 / e.n
e["sesgo_HR"] = e.HR_era5 - e.HR_isd
e["T_isd"] = e.sumT_isd / e.n; e["T_era5"] = e.sumT_era5 / e.n
e["sesgo_T"] = e.T_era5 - e.T_isd
e["frac_moj_isd"] = e.moj_isd / e.n; e["frac_moj_era5"] = e.moj_era5 / e.n
tw = ah.groupby(["usaf", "wban"]).agg(anios_horarios=("anio", "count"), TOW_isd=("TOW_isd", "mean"), TOW_era5=("TOW_era5", "mean")).reset_index()
e = e.merge(tw, on=["usaf", "wban"], how="left")
e = e[e.n >= 1000].sort_values(["region", "nombre"])
e.drop(columns=[c for c in e.columns if c.startswith("sum")]).to_csv(os.path.join(D, "resumen_estaciones.csv"), index=False, float_format="%.4g")

r = e.groupby("region").agg(estaciones=("nombre", "count"), sesgo_HR_mediana=("sesgo_HR", "median"),
                            sesgo_HR_min=("sesgo_HR", "min"), sesgo_HR_max=("sesgo_HR", "max"),
                            sesgo_T_mediana=("sesgo_T", "median"),
                            frac_moj_isd_mediana=("frac_moj_isd", "median"), frac_moj_era5_mediana=("frac_moj_era5", "median"),
                            con_TOW=("anios_horarios", lambda s: int(s.notna().sum())),
                            TOW_isd_mediana=("TOW_isd", "median"), TOW_era5_mediana=("TOW_era5", "median")).reset_index()
r.to_csv(os.path.join(D, "resumen_regiones.csv"), index=False, float_format="%.4g")

# período MICAT
mi = x[(x.periodo == "1993-1994")].groupby(["usaf", "wban", "nombre", "lat", "lon"]).agg(
    n=("n", "sum"), horas=("horas_mes", "sum"), moj_isd=("moj_isd", "sum"), moj_era5=("moj_era5", "sum"),
    sumHR_isd=("sumHR_isd", "sum"), sumHR_era5=("sumHR_era5", "sum")).reset_index()
mi["cobertura"] = mi.n / mi.horas
mi["HR_isd"] = mi.sumHR_isd / mi.n; mi["HR_era5"] = mi.sumHR_era5 / mi.n
mi["TOW_isd_si_cobertura>=0.7"] = np.where(mi.cobertura >= 0.7, mi.moj_isd / mi.n * 8760, np.nan)
mi["TOW_era5_mismas_horas"] = mi.moj_era5 / mi.n * 8760
mi = mi.drop(columns=["sumHR_isd", "sumHR_era5"])
mi.to_csv(os.path.join(D, "micat_1993_1994_isd.csv"), index=False, float_format="%.4g")

pd.set_option("display.width", 250)
print("Por región (estaciones con >= 1000 observaciones válidas):")
print(r.round(2).to_string(index=False))
print("\nEstaciones con TOW (años horarios):")
print(e[e.anios_horarios.notna()][["nombre", "region", "elev", "era5_lsm", "anios_horarios", "HR_isd", "HR_era5", "TOW_isd", "TOW_era5"]].round(1).to_string(index=False))
print("\nPeríodo MICAT 1993-1994 (estaciones ISD con datos):")
print(mi[["nombre", "lat", "lon", "n", "cobertura", "HR_isd", "HR_era5", "TOW_isd_si_cobertura>=0.7", "TOW_era5_mismas_horas"]].round(2).to_string(index=False))
