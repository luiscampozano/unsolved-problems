"""F5a — Recurso solar y eólico mensual 2001–2024 sobre Ecuador continental,
desde NASA POWER (API pública, sin clave; dominio público).
  ALLSKY_SFC_SW_DWN: irradiación solar global horizontal (kWh/m²/día), grilla ~0,5°
  WS50M:             velocidad media del viento a 50 m (m/s), grilla 0,5° × 0,625° (MERRA-2)
Caja: lat −5 a 1,5; lon −81 a −75. Galápagos fuera.
Salida: data/raw/nasa_power/<parametro>.json (crudo) y results/power_mensual.csv (largo)
"""
import json, sys, time
from pathlib import Path
import pandas as pd, requests

BASE = Path(__file__).resolve().parents[1]
RAW = BASE / "data/raw/nasa_power"
URL = ("https://power.larc.nasa.gov/api/temporal/monthly/regional?parameters={p}&community=RE"
       "&latitude-min=-5&latitude-max=1.5&longitude-min=-81&longitude-max=-75&start=2001&end=2024&format=json")
RAW.mkdir(parents=True, exist_ok=True)
filas = []
for p in ["ALLSKY_SFC_SW_DWN", "WS50M"]:
    f = RAW / f"{p}.json"
    if not f.exists():
        r = requests.get(URL.format(p=p), timeout=600); r.raise_for_status()
        f.write_bytes(r.content); time.sleep(2)
    d = json.loads(f.read_text())
    for ft in d["features"]:
        lon, lat = ft["geometry"]["coordinates"][:2]
        for k, v in ft["properties"]["parameter"][p].items():
            if k.endswith("13") or v is None or v < -900:      # '13' = promedio anual
                continue
            filas.append((p, lat, lon, int(k[:4]), int(k[4:]), v))
df = pd.DataFrame(filas, columns=["parametro", "lat", "lon", "anio", "mes", "valor"])
df.to_csv(BASE / "results/power_mensual.csv", index=False)
print(df.groupby("parametro").agg(celdas=("lat", lambda s: len(set(zip(s, df.loc[s.index, "lon"])))),
                                  anios=("anio", "nunique")))
