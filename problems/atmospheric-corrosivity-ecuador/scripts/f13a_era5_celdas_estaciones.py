"""F13a: series horarias de T y HR de ERA5 en las celdas de las estaciones ISD y
MICAT (para corregir el ciclo diario hora por hora en F13b).
Meses: 1993-1994 y 2015-2024.
Uso: python scripts/f13a_era5_celdas_estaciones.py --shard i --nshards 8
Salida: results/f13a/AAAAMM.npz con celdas (i, j), T (°C) y HR (%) como float16 [horas x celdas]
"""
import sys, os, argparse
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
import pandas as pd
from era5_ncar import leer_mes, LAT, LON
from iso9223 import rh_magnus
from geo import celda

AQUI = os.path.dirname(__file__)
MESES = [(y, m) for y in (1993, 1994) for m in range(1, 13)] + [(y, m) for y in range(2015, 2025) for m in range(1, 13)]
ap = argparse.ArgumentParser()
ap.add_argument("--shard", type=int, default=0); ap.add_argument("--nshards", type=int, default=1); ap.add_argument("--solo", default="")
a = ap.parse_args()
lista = [ym for k, ym in enumerate(MESES) if k % a.nshards == a.shard]
if a.solo:
    lista = [(int(a.solo[:4]), int(a.solo[4:]))]
inv = np.load(os.path.join(AQUI, "..", "data", "era5_invariantes.npz"))
est = pd.read_csv(os.path.join(AQUI, "..", "data", "isd", "estaciones_ec.csv"))
mic = pd.read_csv(os.path.join(AQUI, "..", "data", "micat_ecuador_1993_94.csv"))
cs = set()
for la, lo in list(zip(est.LAT, est.LON)) + list(zip(mic.lat, mic.lon)):
    if LAT.min() - 0.3 <= la <= LAT.max() + 0.3 and LON.min() - 0.3 <= lo <= LON.max() + 0.3:
        cs.add(tuple(int(v) for v in celda(la, lo, LAT, LON, inv["lsm"])))
cs = np.array(sorted(cs))
D = os.path.join(AQUI, "..", "results", "f13a"); os.makedirs(D, exist_ok=True)
for y, m in lista:
    T = leer_mes("2t", y, m); Td = leer_mes("2d", y, m)
    RH = np.minimum(rh_magnus(T, Td), 100.0)
    np.savez_compressed(os.path.join(D, f"{y}{m:02d}.npz"), celdas=cs,
                        T=(T[:, cs[:, 0], cs[:, 1]] - 273.15).astype(np.float16),
                        RH=RH[:, cs[:, 0], cs[:, 1]].astype(np.float16))
    print(f"{y}-{m:02d}: {len(cs)} celdas", flush=True)
