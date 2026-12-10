"""F3a — Caudal diario GloFAS (reanálisis v4, vía API pública de Open-Meteo
Flood, sin clave) 1984–2025 en una ventana de celdas alrededor de cada toma.

Por qué una ventana: la grilla de GloFAS (~0,05°) no coincide exactamente con
el río real; la celda correcta se elige DESPUÉS (f3b) con una regla fija
documentada, comparando con el caudal observado de CENACE en los años de
calibración (≤ 2022). Las coordenadas centrales son aproximadas (de mapas
públicos) y por eso la ventana es de ±0,25° (≈ ±28 km).

Salida: data/raw/glofas/<central>.csv.gz  (fecha + una columna por celda 'lat_lon')
"""
import gzip, json, sys, time
from pathlib import Path
import numpy as np, pandas as pd, requests

BASE = Path(__file__).resolve().parents[1]
OUT = BASE / "data/raw/glofas"
TOMAS = {  # serie de caudal (nombre en la serie maestra): (lat, lon) aproximados de la toma/presa
    "Paute natural": (-2.58, -78.57),       # presa Amaluza (afluente total al complejo)
    "Mazar": (-2.58, -78.62),
    "Coca Codo Sinclair": (-0.13, -77.68),  # captación El Salado (ríos Quijos + Salado)
    "Agoyán": (-1.40, -78.38),
    "Delsitanisagua": (-4.00, -78.90),
    "Daule-Peripa": (-0.95, -79.70),
    "Minas San Francisco": (-3.30, -79.45),
}
PASO = 0.05
MEDIO = int(__import__("os").environ.get("GLOFAS_MEDIO", "5"))   # 5 → 11 × 11 celdas; 3 → 7 × 7 (menos carga para la API)
URL = "https://flood-api.open-meteo.com/v1/flood"


def pedir(lats, lons):
    for intento in range(8):
        try:
            r = requests.get(URL, params={
            "latitude": ",".join(f"{x:.3f}" for x in lats),
            "longitude": ",".join(f"{x:.3f}" for x in lons),
            "daily": "river_discharge", "start_date": "1984-01-01", "end_date": "2025-12-31"},
            timeout=300)
        except requests.exceptions.RequestException as ex:
            print("  error de red", ex.__class__.__name__, "reintento", intento, file=sys.stderr)
            time.sleep(20 * (intento + 1)); continue
        if r.status_code == 200:
            d = r.json()
            return d if isinstance(d, list) else [d]
        print("  HTTP", r.status_code, "reintento", intento, file=sys.stderr)
        time.sleep(20 * (intento + 1))
    raise RuntimeError("Open-Meteo no respondió")


def main(solo=None):
    OUT.mkdir(parents=True, exist_ok=True)
    for c, (la, lo) in TOMAS.items():
        if solo and c != solo:
            continue
        dest = OUT / (c.replace(" ", "_") + ".csv.gz")
        if dest.exists():
            print("ya existe", dest.name); continue
        pts = [(la + i * PASO, lo + j * PASO) for i in range(-MEDIO, MEDIO + 1) for j in range(-MEDIO, MEDIO + 1)]
        cols, fechas = {}, None
        for k in range(0, len(pts), 25):
            lote = pts[k:k + 25]
            res = pedir([p[0] for p in lote], [p[1] for p in lote])
            for x in res:
                fechas = x["daily"]["time"]
                cols[f"{x['latitude']:.3f}_{x['longitude']:.3f}"] = x["daily"]["river_discharge"]
            time.sleep(2)
        df = pd.DataFrame(cols, index=pd.to_datetime(fechas)).astype(float)
        df.index.name = "fecha"
        df.to_csv(dest, float_format="%.2f", compression="gzip")
        print(c, df.shape, "celdas únicas:", df.columns.nunique())


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else None)
