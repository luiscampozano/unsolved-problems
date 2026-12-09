"""F13d: mapa y resumen del TOW 2015-2024 con la corrección de F13 (horaria en la
sierra). Lee results/f13c/*.npz.
Salidas: results/f13/tow_mapa.npz, results/f13/resumen_region.csv,
results/f13/mapa_tow_final.png
"""
import sys, os, glob
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
import pandas as pd
from era5_ncar import LAT, LON
from geo import mascara_ecuador, region
from iso9223 import nivel_tow

AQUI = os.path.dirname(__file__)
R = os.path.join(AQUI, "..", "results")
inv = np.load(os.path.join(AQUI, "..", "data", "era5_invariantes.npz"))
acc = None
for f in sorted(glob.glob(os.path.join(R, "f13c", "*.npz"))):
    z = np.load(f)
    v = {k: z[k].astype(float) for k in ("moj0", "moj", "moj_bajo", "moj_alto")}
    v["n"] = float(z["n"]); idx = z["idx"]
    acc = v if acc is None else {k: acc[k] + v[k] for k in acc}
assert acc["n"] == sum(24 * d for d in [366, 365, 365, 365, 366, 365, 365, 365, 366, 365]), acc["n"]
tow = {k: acc[k] / acc["n"] * 8760 for k in ("moj0", "moj", "moj_bajo", "moj_alto")}
ii, jj = np.unravel_index(idx, (LAT.size, LON.size))
reg = np.array([region(LAT[i], LON[j], inv["z_m"][i, j]) for i, j in zip(ii, jj)])
np.savez_compressed(os.path.join(R, "f13", "tow_mapa.npz"), idx=idx, region=reg, **tow)
d = pd.DataFrame(dict(region=reg, sin_corr=tow["moj0"], corregido=tow["moj"], banda_baja=tow["moj_bajo"], banda_alta=tow["moj_alto"],
                      lsm=inv["lsm"][ii, jj]))
d["nivel"] = [nivel_tow(v) for v in d.corregido]
d["nivel_bajo"] = [nivel_tow(v) for v in d.banda_baja]; d["nivel_alto"] = [nivel_tow(v) for v in d.banda_alta]
r = d.groupby("region").agg(celdas=("region", "size"), sin_corr_mediana=("sin_corr", "median"), corregido_mediana=("corregido", "median"),
                            corregido_p10=("corregido", lambda s: s.quantile(0.1)), corregido_p90=("corregido", lambda s: s.quantile(0.9)),
                            banda_baja_mediana=("banda_baja", "median"), banda_alta_mediana=("banda_alta", "median"),
                            t3=("nivel", lambda s: int((s == "t3").sum())), t4=("nivel", lambda s: int((s == "t4").sum())),
                            t5=("nivel", lambda s: int((s == "t5").sum())),
                            banda_cruza_nivel=("nivel_bajo", lambda s: 0)).reset_index()
r["banda_cruza_nivel"] = [int((d[d.region == g].nivel_bajo != d[d.region == g].nivel_alto).sum()) for g in r.region]
r.to_csv(os.path.join(R, "f13", "resumen_region.csv"), index=False, float_format="%.0f")
pd.set_option("display.width", 220)
print(r.to_string(index=False))

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import BoundaryNorm, ListedColormap
m, anillos = mascara_ecuador(LAT, LON)
G = np.full(LAT.size * LON.size, np.nan); G[idx] = tow["moj"]; G = G.reshape(LAT.size, LON.size)
C = np.full(LAT.size * LON.size, np.nan); C[idx] = (d.nivel_bajo != d.nivel_alto).astype(float); C = C.reshape(LAT.size, LON.size)
bordes = [0, 2500, 4000, 5500, 7000, 8760]
cmap = ListedColormap(["#d6e6f5", "#9cc3e6", "#5a97cf", "#2a64a8", "#0b3b73"]); norm = BoundaryNorm(bordes, cmap.N)
fig, ax = plt.subplots(figsize=(6.5, 6))
pc = ax.pcolormesh(LON, LAT, G, cmap=cmap, norm=norm, shading="nearest")
yy, xx = np.where(C == 1)
ax.plot(LON[xx], LAT[yy], ".", color="#f2b134", ms=3)
for an in anillos:
    ax.plot(an[:, 0], an[:, 1], color="#333333", lw=0.5)
ax.set_xlim(-81.3, -75.0); ax.set_ylim(-5.1, 1.6); ax.set_aspect("equal"); ax.tick_params(labelsize=7)
cb = fig.colorbar(pc, ax=ax, ticks=bordes, shrink=0.8)
cb.ax.set_yticklabels(["0", "2500 (t3|t4)", "4000", "5500 (t4|t5)", "7000", "8760"], fontsize=7)
cb.set_label("Tiempo de humectación (h/año), 2015-2024", fontsize=8)
ax.set_title("TOW ERA5 corregido (sierra: hora por hora con estaciones NOAA).\n"
             "Punto amarillo: la banda de incertidumbre cruza un nivel tau. Costa seca: no fiable.", fontsize=8)
fig.savefig(os.path.join(R, "f13", "mapa_tow_final.png"), dpi=150, bbox_inches="tight")
