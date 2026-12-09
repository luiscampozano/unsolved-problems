"""F8a: histograma mensual de la HR horaria de ERA5 por celda, para poder
corregir la HR (desplazamiento) y recalcular el tiempo de humectación sin volver
a leer ERA5. Celdas: Ecuador (polígono) + celdas usadas por estaciones ISD y MICAT.
Bins de 0,5 % de HR (0-100 %, 200 bins); solo horas con T > 0 °C; se guarda
también el número de horas con T <= 0 °C.
Uso: python scripts/f8a_hist_rh.py --shard i --nshards 8
Salida: results/f8a/AAAAMM.npz (idx = índices planos de celdas; h = uint16 [celdas x 200])
"""
import sys, os, argparse
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
import pandas as pd
from era5_ncar import leer_mes, LAT, LON
from iso9223 import rh_magnus
from geo import mascara_ecuador, celda

AQUI = os.path.dirname(__file__)
MESES = [(y, m) for y in (1993, 1994) for m in range(1, 13)] + \
        [(y, m) for y in range(2015, 2025) for m in range(1, 13)]
ap = argparse.ArgumentParser()
ap.add_argument("--shard", type=int, default=0)
ap.add_argument("--nshards", type=int, default=1)
ap.add_argument("--solo", default="")
a = ap.parse_args()
lista = [ym for k, ym in enumerate(MESES) if k % a.nshards == a.shard]
if a.solo:
    lista = [(int(a.solo[:4]), int(a.solo[4:]))]

inv = np.load(os.path.join(AQUI, "..", "data", "era5_invariantes.npz"))
m, _ = mascara_ecuador(LAT, LON)
est = pd.read_csv(os.path.join(AQUI, "..", "data", "isd", "estaciones_ec.csv"))
mic = pd.read_csv(os.path.join(AQUI, "..", "data", "micat_ecuador_1993_94.csv"))
for la, lo in list(zip(est.LAT, est.LON)) + list(zip(mic.lat, mic.lon)):
    if LAT.min() - 0.3 <= la <= LAT.max() + 0.3 and LON.min() - 0.3 <= lo <= LON.max() + 0.3:
        i, j = celda(la, lo, LAT, LON, inv["lsm"])
        m[i, j] = True
idx = np.flatnonzero(m)
D = os.path.join(AQUI, "..", "results", "f8a"); os.makedirs(D, exist_ok=True)
for y, mes in lista:
    T = leer_mes("2t", y, mes); Td = leer_mes("2d", y, mes)
    RH = np.minimum(rh_magnus(T, Td), 100.0).reshape(T.shape[0], -1)[:, idx]
    Tc = (T - 273.15).reshape(T.shape[0], -1)[:, idx]
    b = np.clip((RH / 0.5).astype(int), 0, 199)
    h = np.zeros((idx.size, 200), np.uint16)
    for k in range(idx.size):
        ok = Tc[:, k] > 0
        h[k] = np.bincount(b[ok, k], minlength=200)
    frio = (Tc <= 0).sum(0).astype(np.uint16)
    np.savez_compressed(os.path.join(D, f"{y}{mes:02d}.npz"), idx=idx, h=h, frio=frio, nh=T.shape[0])
    print(f"{y}-{mes:02d}: {idx.size} celdas", flush=True)
