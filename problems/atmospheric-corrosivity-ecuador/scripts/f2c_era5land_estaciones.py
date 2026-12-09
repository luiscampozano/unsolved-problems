"""F2c: tiempo de humectación con ERA5-Land (0,1°) en las 5 estaciones MICAT,
1993-1994, vía la API de archivo de Open-Meteo (gratuita, sin clave; modelo
era5_land). Open-Meteo ajusta la temperatura a la altura del punto con un modelo
digital de terreno de 90 m (según su documentación) [SUPUESTO: no se corrige otra vez].
Descargas crudas: results/f2c/openmeteo_era5land_<estacion>_1993_1994.csv
(en Actions, una estación por máquina: --shard i --nshards 8; la IP del entorno
de Claude recibe 429 de Open-Meteo).
Salida: results/f2/tow_era5land_estaciones.csv (cuando están las 5 descargas)
"""
import sys, os, io, time, json, argparse, urllib.request
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import pandas as pd
from iso9223 import nivel_tow, r_acero, r_zinc, categoria

AQUI = os.path.dirname(__file__)
ap = argparse.ArgumentParser()
ap.add_argument("--shard", type=int, default=-1)
ap.add_argument("--nshards", type=int, default=1)
a = ap.parse_args()
CR = os.path.join(AQUI, "..", "results", "f2c"); os.makedirs(CR, exist_ok=True)
est = pd.read_csv(os.path.join(AQUI, "..", "data", "micat_ecuador_1993_94.csv"))
filas = []
for k, r in est.iterrows():
    if a.shard >= 0 and k % a.nshards != a.shard:
        continue
    nombre = r.estacion.replace(" ", "_")
    f = os.path.join(CR, f"openmeteo_era5land_{nombre}_1993_1994.csv")
    if not os.path.exists(f):
        u = ("https://archive-api.open-meteo.com/v1/archive?"
             f"latitude={r.lat}&longitude={r.lon}&start_date=1993-01-01&end_date=1994-12-31"
             "&hourly=temperature_2m,relative_humidity_2m&models=era5_land&timezone=GMT")
        d = json.load(urllib.request.urlopen(u, timeout=120))
        h = pd.DataFrame(d["hourly"])
        h.attrs = {}
        with open(f, "w") as fh:
            fh.write(f"# fuente: {u}\n# punto_modelo: lat={d['latitude']} lon={d['longitude']} elevacion={d.get('elevation')}\n")
            h.to_csv(fh, index=False)
        time.sleep(3)
    if a.shard >= 0:
        print("descargado", f); continue
    meta = open(f).readlines()[1]
    h = pd.read_csv(f, comment="#")
    h = h.dropna()
    nh = len(h)
    tow = ((h.relative_humidity_2m > 80) & (h.temperature_2m > 0)).sum() * 8760 / nh
    T, RH = h.temperature_2m.mean(), h.relative_humidity_2m.mean()
    filas.append(dict(estacion=r.estacion, punto_modelo=meta.strip("# \n"), horas_validas=nh,
                      T_med=r.T_C, T_era5land=T, HR_med=r.HR_pct, HR_era5land=RH,
                      TDH_med=r.TDH_h, TOW_era5land=tow, tau_med=nivel_tow(r.TDH_h), tau_era5land=nivel_tow(tow),
                      acero_med=(r.acero_p1 + r.acero_p2 + r.acero_p3) / 3,
                      acero_Bland=r_acero(T, RH, r.Pd_mgm2d, r.Sd_mgm2d),
                      zinc_med=(r.zinc_p1 + r.zinc_p2 + r.zinc_p3) / 3,
                      zinc_Bland=r_zinc(T, RH, r.Pd_mgm2d, r.Sd_mgm2d)))
if a.shard >= 0:
    sys.exit(0)
o = pd.DataFrame(filas)
for m in ("acero", "zinc"):
    o[f"cat_{m}_med"] = [categoria(v, m) for v in o[f"{m}_med"]]
    o[f"cat_{m}_Bland"] = [categoria(v, m) for v in o[f"{m}_Bland"]]
o.to_csv(os.path.join(AQUI, "..", "results", "f2", "tow_era5land_estaciones.csv"), index=False, float_format="%.4g")
pd.set_option("display.width", 250)
print(o.drop(columns=["punto_modelo"]).round(2).to_string(index=False))
print(o[["estacion", "punto_modelo"]].to_string(index=False))
