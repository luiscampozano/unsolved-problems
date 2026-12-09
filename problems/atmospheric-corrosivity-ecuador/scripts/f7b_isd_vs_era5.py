"""F7b: ERA5 frente a observaciones horarias NOAA ISD-Lite, a LAS MISMAS HORAS.
Para cada mes (1993-1994 y 2015-2024) y cada estación con datos: se toma la celda
ERA5 de 0,25° (celda de tierra más cercana dentro de 0,3°, o la de más tierra)
y se comparan, solo en las horas con observación válida de T y punto de rocío:
horas con HR>80 % y T>0 °C, suma de HR y suma de T.
Uso: python scripts/f7b_isd_vs_era5.py --shard i --nshards 8
Salida: results/f7/AAAAMM.csv
"""
import sys, os, gzip, math, argparse
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
import pandas as pd
from era5_ncar import leer_mes, LAT, LON
from iso9223 import rh_magnus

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
est = pd.read_csv(os.path.join(AQUI, "..", "data", "isd", "estaciones_ec.csv"), dtype={"USAF": str, "WBAN": str})
LA, LO = np.meshgrid(LAT, LON, indexing="ij")


def celda(lat, lon, radio=0.3):
    dist = np.hypot(LA - lat, (LO - lon) * math.cos(math.radians(lat)))
    d1 = np.where(inv["lsm"] >= 0.5, dist, np.inf)
    if d1.min() <= radio:
        return np.unravel_index(np.argmin(d1), d1.shape)
    l2 = np.where(dist <= radio, inv["lsm"], -1)
    return np.unravel_index(np.argmax(l2), l2.shape)


def leer_isd(f):
    cols = ["y", "m", "d", "h", "T", "Td"]
    with gzip.open(f, "rt") as fh:
        x = pd.read_csv(fh, sep=r"\s+", header=None, usecols=range(6), names=cols)
    x = x[(x["T"] != -9999) & (x["Td"] != -9999)].copy()
    x["T"] /= 10.0; x["Td"] /= 10.0
    return x


D = os.path.join(AQUI, "..", "results", "f7"); os.makedirs(D, exist_ok=True)
for y, m in lista:
    filas, cache = [], None
    for _, s in est.iterrows():
        if not (LAT.min() - 0.3 <= s.LAT <= LAT.max() + 0.3 and LON.min() - 0.3 <= s.LON <= LON.max() + 0.3):
            continue
        f = os.path.join(AQUI, "..", "data", "isd", f"{s.USAF}-{s.WBAN}-{y}.gz")
        if not os.path.exists(f):
            continue
        x = leer_isd(f)
        x = x[x.m == m]
        if len(x) == 0:
            continue
        if cache is None:
            T = leer_mes("2t", y, m); Td = leer_mes("2d", y, m)
            RH = np.minimum(rh_magnus(T, Td), 100.0); Tc = T - 273.15
            cache = True
        i, j = celda(s.LAT, s.LON)
        t = ((x.d.values - 1) * 24 + x.h.values).astype(int)
        ok = (t >= 0) & (t < Tc.shape[0])
        x, t = x[ok], t[ok]
        rh_o = np.minimum(rh_magnus(x["T"].values + 273.15, x["Td"].values + 273.15), 100.0)
        te, rhe = Tc[t, i, j], RH[t, i, j]
        filas.append(dict(usaf=s.USAF, wban=s.WBAN, nombre=s["STATION NAME"], lat=s.LAT, lon=s.LON,
                          elev=s["ELEV(M)"], anio=y, mes=m, n=len(x),
                          dias_con_dato=x.d.nunique(), horas_mes=Tc.shape[0],
                          era5_lat=LAT[i], era5_lon=LON[j], era5_lsm=inv["lsm"][i, j], era5_z=inv["z_m"][i, j],
                          moj_isd=int(((rh_o > 80) & (x["T"].values > 0)).sum()),
                          moj_era5=int(((rhe > 80) & (te > 0)).sum()),
                          sumHR_isd=rh_o.sum(), sumHR_era5=rhe.sum(),
                          sumT_isd=x["T"].values.sum(), sumT_era5=te.sum()))
    pd.DataFrame(filas).to_csv(os.path.join(D, f"{y}{m:02d}.csv"), index=False, float_format="%.6g")
    print(f"{y}-{m:02d}: {len(filas)} estaciones", flush=True)
