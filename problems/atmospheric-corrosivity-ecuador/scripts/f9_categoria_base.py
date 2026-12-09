"""F9: mapa de la categoría de corrosividad "base" (lejos del mar y de la
industria) para acero y zinc, con su incertidumbre.

Clima: medias 2015-2024 de ERA5 0,25° (F1), corregidas en la sierra con la
mediana del sesgo de las estaciones (F7e): HR - D_HR y T - D_T.
Contaminación de fondo [SUPUESTO, de las estaciones MICAT no marinas ni
industriales, Guayaquil y Riobamba 1993-94]: Pd = 1,5 y Sd = 2 mg/(m²·d).
FDR ISO 9223 (ec. 1 y 2) -> categoría central; banda de la Tabla A.1
(estimación x0,67 a x1,5) -> categoría baja y alta.
El mapa NO vale en la franja costera con sal ni junto a refinerías: allí manda el
cloruro o el SO2 (ver F6 para los umbrales de cloruros).
Salidas: results/f9/categoria_base.csv (por celda), results/f9/resumen.csv,
results/f9/mapa_categoria_base.png
"""
import sys, os, glob
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
import pandas as pd
from era5_ncar import LAT, LON
from geo import mascara_ecuador, region
from iso9223 import r_acero, r_zinc, categoria, CATS

AQUI = os.path.dirname(__file__)
R = os.path.join(AQUI, "..", "results")
PD, SD = 1.5, 2.0
inv = np.load(os.path.join(AQUI, "..", "data", "era5_invariantes.npz"))
e = pd.read_csv(os.path.join(R, "f7e", "sesgo_loo.csv"))
D_HR = float(e[e.region == "Sierra"].sesgo.median())
D_T = float(e[e.region == "Sierra"].sesgo_T.median())

n = sT = sH = 0
for f in sorted(glob.glob(os.path.join(R, "era5_mensual", "20*.npz"))):
    z = np.load(f)
    if 2015 <= int(os.path.basename(f)[:4]) <= 2024:
        n = n + z["n"]; sT = sT + z["sumT"]; sH = sH + z["sumRH"]
T, H = sT / n, sH / n
m, anillos = mascara_ecuador(LAT, LON)
filas = []
for i in range(LAT.size):
    for j in range(LON.size):
        if not m[i, j] or LON[j] < -85:
            continue
        reg = region(LAT[i], LON[j], inv["z_m"][i, j])
        t, h = T[i, j], H[i, j]
        if reg == "Sierra":
            t, h = t - D_T, h - D_HR
        fila = dict(lat=LAT[i], lon=LON[j], z=inv["z_m"][i, j], region=reg, T=t, HR=h)
        for met, fn in (("acero", r_acero), ("zinc", r_zinc)):
            r = fn(t, h, PD, SD)
            fila[met] = r
            fila[f"cat_{met}"] = categoria(r, met)
            fila[f"cat_{met}_baja"] = categoria(r * 0.67, met)
            fila[f"cat_{met}_alta"] = categoria(r * 1.5, met)
        filas.append(fila)
o = pd.DataFrame(filas)
os.makedirs(os.path.join(R, "f9"), exist_ok=True)
o.to_csv(os.path.join(R, "f9", "categoria_base.csv"), index=False, float_format="%.4g")
print(f"correcciones sierra: HR -{D_HR:.2f} pts, T -({D_T:.2f}) °C; Pd={PD}, Sd={SD}")
res = []
for reg, g in o.groupby("region"):
    for met in ("acero", "zinc"):
        res.append(dict(region=reg, metal=met, celdas=len(g), r_mediana=g[met].median(), r_p10=g[met].quantile(0.1),
                        r_p90=g[met].quantile(0.9), **{c: int((g[f"cat_{met}"] == c).sum()) for c in CATS[:4]},
                        celdas_banda_cruza_limite=int((g[f"cat_{met}_baja"] != g[f"cat_{met}_alta"]).sum())))
res = pd.DataFrame(res)
res.to_csv(os.path.join(R, "f9", "resumen.csv"), index=False, float_format="%.3g")
pd.set_option("display.width", 220)
print(res.round(2).to_string(index=False))

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap, BoundaryNorm
fig, axs = plt.subplots(1, 2, figsize=(11, 5.2))
cm = ListedColormap(["#f3efe0", "#d9c27a", "#b5651d", "#6b2c0f"]); nm = BoundaryNorm([-0.5, 0.5, 1.5, 2.5, 3.5], 4)
for ax, met in zip(axs, ("acero", "zinc")):
    g = np.full((LAT.size, LON.size), np.nan)
    for _, r in o.iterrows():
        g[int(round((2.0 - r.lat) / 0.25)), int(round((r.lon + 92) / 0.25))] = CATS.index(r[f"cat_{met}"])
    pc = ax.pcolormesh(LON, LAT, g, cmap=cm, norm=nm, shading="nearest")
    cruza = o[o[f"cat_{met}_baja"] != o[f"cat_{met}_alta"]]
    ax.plot(cruza.lon, cruza.lat, ".", color="#222222", ms=2)
    for an in anillos:
        ax.plot(an[:, 0], an[:, 1], color="#333333", lw=0.5)
    ax.set_xlim(-81.3, -75.0); ax.set_ylim(-5.1, 1.6); ax.set_aspect("equal"); ax.tick_params(labelsize=7)
    ax.set_title(f"{met}: categoría base (Pd={PD}, Sd={SD})", fontsize=9)
cb = fig.colorbar(pc, ax=axs, ticks=[0, 1, 2, 3], shrink=0.7); cb.ax.set_yticklabels(CATS[:4], fontsize=8)
fig.suptitle("Categoría ISO 9223 estimada LEJOS del mar y de la industria. Punto: la banda -33/+50 % cruza un límite. "
             "No válido en la franja costera con sal ni junto a refinerías.", fontsize=8)
fig.savefig(os.path.join(R, "f9", "mapa_categoria_base.png"), dpi=150, bbox_inches="tight")
