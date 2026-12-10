"""F7d: TOW en más estaciones ISD con un estimador estratificado por hora del día.
Muchas estaciones no son horarias (p. ej. observan cada 3 h, o solo de día). Para no
sesgar la fracción de horas mojadas, se agrupan las observaciones en 8 bloques de
3 h (UTC) y se promedia la fracción mojada de cada bloque (cada bloque pesa 1/8).
Requisito [SUPUESTO]: por año, los 8 bloques con >= 30 observaciones válidas.
ERA5: TOW de todas las horas en la celda (agregados mensuales de F1, misma celda
que en F7b). Período 2015-2024.
Salidas: results/f7/tow_estratificado_estaciones.csv, results/f7/tow_isd_vs_era5.png
"""
import sys, os, gzip, glob, math
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
import pandas as pd
from iso9223 import rh_magnus, nivel_tow
from era5_ncar import LAT, LON

AQUI = os.path.dirname(__file__)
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

# ERA5 todas las horas, por año y celda
era = {}
for y in range(2015, 2025):
    n = moj = 0
    for f in sorted(glob.glob(os.path.join(AQUI, "..", "results", "era5_mensual", f"{y}*.npz"))):
        z = np.load(f); n = n + z["n"]; moj = moj + z["tow"]
    era[y] = moj / n * 8760

filas = []
for _, s in est.iterrows():
    if not (-5.6 <= s.LAT <= 2.1 and -92.1 <= s.LON <= -74.9):
        continue
    i, j = celda(s.LAT, s.LON)
    for y in range(2015, 2025):
        f = os.path.join(AQUI, "..", "data", "isd", f"{s.USAF}-{s.WBAN}-{y}.gz")
        if not os.path.exists(f):
            continue
        with gzip.open(f, "rt") as fh:
            x = pd.read_csv(fh, sep=r"\s+", header=None, usecols=range(6), names=["y", "m", "d", "h", "T", "Td"])
        x = x[(x["T"] != -9999) & (x["Td"] != -9999)]
        if len(x) == 0:
            continue
        T = x["T"].values / 10; rh = np.minimum(rh_magnus(T + 273.15, x["Td"].values / 10 + 273.15), 100)
        b = (x.h.values // 3)
        moj = (rh > 80) & (T > 0)
        cnt = np.bincount(b, minlength=8); w = np.bincount(b, weights=moj, minlength=8)
        if (cnt >= 30).all():
            filas.append(dict(usaf=s.USAF, wban=s.WBAN, nombre=s["STATION NAME"], lat=s.LAT, lon=s.LON, elev=s["ELEV(M)"],
                              anio=y, n=len(x), TOW_isd=(w / cnt).mean() * 8760, TOW_era5=era[y][i, j],
                              era5_lsm=inv["lsm"][i, j]))
o = pd.DataFrame(filas)
r = o.groupby(["usaf", "wban", "nombre", "lat", "lon", "elev", "era5_lsm"]).agg(anios=("anio", "count"), TOW_isd=("TOW_isd", "mean"),
                                                                              TOW_era5=("TOW_era5", "mean")).reset_index()
from geo import region  # regla común (corregido tras la auditoría de Gemini)
r["region"] = [region(a, b, c) for a, b, c in zip(r.lat, r.lon, r.elev)]
r["razon_era5_isd"] = r.TOW_era5 / r.TOW_isd
r["tau_isd"] = [nivel_tow(v) for v in r.TOW_isd]; r["tau_era5"] = [nivel_tow(v) for v in r.TOW_era5]
r = r.sort_values(["region", "nombre"])
r.to_csv(os.path.join(AQUI, "..", "results", "f7", "tow_estratificado_estaciones.csv"), index=False, float_format="%.4g")
pd.set_option("display.width", 220)
print(r[["nombre", "region", "elev", "era5_lsm", "anios", "TOW_isd", "TOW_era5", "razon_era5_isd", "tau_isd", "tau_era5"]].round(2).to_string(index=False))
print("\nmediana de la razón ERA5/ISD por región:")
print(r.groupby("region").razon_era5_isd.agg(["count", "median", "min", "max"]).round(2).to_string())
print("coincidencia de nivel tau:", int((r.tau_isd == r.tau_era5).sum()), "/", len(r))

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
fig, ax = plt.subplots(figsize=(5.5, 5.2))
mark = {"Costa": "o", "Sierra": "^", "Oriente": "s", "Galapagos": "D"}
for reg, g in r.groupby("region"):
    ax.plot(g.TOW_isd, g.TOW_era5, mark[reg], ms=6, mfc="none", mec="#1f4e8c", label=f"{reg} ({len(g)})")
ax.plot([0, 8760], [0, 8760], color="#888888", lw=0.8)
for v in (2500, 5500):
    ax.axvline(v, color="#cccccc", lw=0.6); ax.axhline(v, color="#cccccc", lw=0.6)
ax.set_xlim(0, 8760); ax.set_ylim(0, 8760)
ax.set_xlabel("TOW estación NOAA ISD (h/año, estratificado)"); ax.set_ylabel("TOW ERA5 0,25° (h/año)")
ax.set_title("Tiempo de humectación 2015-2024: ERA5 vs estaciones", fontsize=10)
ax.legend(fontsize=8, title="Región (n)", title_fontsize=8)
fig.savefig(os.path.join(AQUI, "..", "results", "f7", "tow_isd_vs_era5.png"), dpi=150, bbox_inches="tight")
