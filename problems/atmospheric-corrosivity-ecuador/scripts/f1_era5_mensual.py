"""F1b: agregados mensuales de ERA5 horario por celda (0,25°), caja Ecuador.
Para cada mes: horas totales, horas de humectación (HR>80 % y T>0 °C, criterio
ISO 9223 Anexo B), suma de T (°C) y suma de HR (%), para medias anuales.
Uso: python scripts/f1_era5_mensual.py --shard i --nshards 8
Salida: results/era5_mensual/AAAAMM.npz
"""
import sys, os, argparse, time
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
from era5_ncar import leer_mes, LAT, LON
from iso9223 import rh_magnus

MESES = [(y, m) for y in (1993, 1994) for m in range(1, 13)] + \
        [(y, m) for y in range(2015, 2025) for m in range(1, 13)]

ap = argparse.ArgumentParser()
ap.add_argument("--shard", type=int, default=0)
ap.add_argument("--nshards", type=int, default=1)
ap.add_argument("--solo", default="")  # p. ej. 199301 para prueba
a = ap.parse_args()
lista = [ym for k, ym in enumerate(MESES) if k % a.nshards == a.shard]
if a.solo:
    lista = [(int(a.solo[:4]), int(a.solo[4:]))]
D = os.path.join(os.path.dirname(__file__), "..", "results", "era5_mensual")
os.makedirs(D, exist_ok=True)
for y, m in lista:
    t0 = time.time()
    T = leer_mes("2t", y, m)
    Td = leer_mes("2d", y, m)
    RH = np.minimum(rh_magnus(T, Td), 100.0)
    Tc = T - 273.15
    moj = (RH > 80.0) & (Tc > 0.0)
    np.savez_compressed(os.path.join(D, f"{y}{m:02d}.npz"), lat=LAT, lon=LON,
                        n=np.full(Tc.shape[1:], Tc.shape[0], float),
                        tow=moj.sum(0).astype(float), sumT=Tc.sum(0), sumRH=RH.sum(0))
    print(f"{y}-{m:02d}: {Tc.shape[0]} h, {time.time()-t0:.0f} s", flush=True)
