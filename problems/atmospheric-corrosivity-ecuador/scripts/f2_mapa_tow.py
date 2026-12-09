"""F2: mapa del tiempo de humectación (TOW) del Ecuador, ERA5 0,25°, 2015-2024.

TOW = horas al año con HR > 80 % y T > 0 °C (ISO 9223:2012, Anexo B), clasificado
en tau1..tau5 (Tabla B.1). Se reportan la media 2015-2024, el año mínimo y el
máximo por celda (variabilidad entre años), solo en celdas del Ecuador (polígono de Natural Earth).

Salidas: results/f2/tow_2015_2024.npz, results/f2/resumen_tow.csv,
results/f2/mapa_tow.png
"""
import sys, os, glob
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
import pandas as pd
from iso9223 import nivel_tow

AQUI = os.path.dirname(__file__)
R = os.path.join(AQUI, "..", "results")
inv = np.load(os.path.join(AQUI, "..", "data", "era5_invariantes.npz"))
lat, lon, lsm, z = inv["lat"], inv["lon"], inv["lsm"], inv["z_m"]
# celdas del Ecuador: centro dentro del polígono (Natural Earth 1:50m) o algún
# vértice del polígono dentro de la celda (para islas más chicas que la celda)
import json
from matplotlib.path import Path
geo = json.load(open(os.path.join(AQUI, "..", "data", "ecuador_ne50m.geojson")))["features"][0]["geometry"]
anillos = [np.array(p[0]) for p in geo["coordinates"]]
LA0, LO0 = np.meshgrid(lat, lon, indexing="ij")
pts = np.c_[LO0.ravel(), LA0.ravel()]
tierra = np.zeros(LA0.shape, bool)
for an in anillos:
    tierra |= Path(an).contains_points(pts).reshape(LA0.shape)
    ii = np.clip(np.round((lat[0] - an[:, 1]) / 0.25).astype(int), 0, lat.size - 1)
    jj = np.clip(np.round((an[:, 0] - lon[0]) / 0.25).astype(int), 0, lon.size - 1)
    tierra[ii, jj] = True

anios = list(range(2015, 2025))
tow_a, T_a, RH_a = [], [], []
for a in anios:
    fs = sorted(glob.glob(os.path.join(R, "era5_mensual", f"{a}*.npz")))
    assert len(fs) == 12, (a, len(fs))
    s = {k: 0 for k in ("n", "tow", "sumT", "sumRH")}
    for f in fs:
        q = np.load(f)
        for k in s:
            s[k] = s[k] + q[k]
    tow_a.append(s["tow"] * 8760.0 / s["n"])  # normalizado a 8760 h (años bisiestos)
    T_a.append(s["sumT"] / s["n"])
    RH_a.append(s["sumRH"] / s["n"])
tow_a, T_a, RH_a = map(np.array, (tow_a, T_a, RH_a))
tow, Tm, RHm = tow_a.mean(0), T_a.mean(0), RH_a.mean(0)
os.makedirs(os.path.join(R, "f2"), exist_ok=True)
np.savez_compressed(os.path.join(R, "f2", "tow_2015_2024.npz"), lat=lat, lon=lon, lsm=lsm, z_m=z,
                    tow_media=tow, tow_min=tow_a.min(0), tow_max=tow_a.max(0), T_media=Tm, RH_media=RHm)

# regiones (aproximación por longitud y altura; [SUPUESTO] solo para resumir)
LA, LO = np.meshgrid(lat, lon, indexing="ij")
region = np.full(lat.size * lon.size, "", dtype=object).reshape(LA.shape)
region[(LO < -85)] = "Galapagos"
cont = LO >= -85
region[cont & (z >= 1500)] = "Sierra (>=1500 m)"
region[cont & (z < 1500) & (LO < -78.5)] = "Costa (<1500 m, oeste de 78,5 W)"
region[cont & (z < 1500) & (LO >= -78.5)] = "Oriente (<1500 m, este de 78,5 W)"

filas = []
for reg in sorted(set(region[tierra])):
    m = tierra & (region == reg)
    niveles = pd.Series([nivel_tow(v) for v in tow[m]]).value_counts().to_dict()
    filas.append(dict(region=reg, celdas=int(m.sum()), tow_p10=np.percentile(tow[m], 10),
                      tow_mediana=np.median(tow[m]), tow_p90=np.percentile(tow[m], 90),
                      celdas_mayormente_mar=int((m & (lsm < 0.5)).sum()),
                      T_mediana=np.median(Tm[m]), HR_mediana=np.median(RHm[m]),
                      **{f"n_{k}": niveles.get(k, 0) for k in ("t1", "t2", "t3", "t4", "t5")},
                      celdas_que_cambian_de_nivel_entre_anios=int(sum(
                          nivel_tow(a) != nivel_tow(b) for a, b in zip(tow_a.min(0)[m], tow_a.max(0)[m])))))
res = pd.DataFrame(filas)
res.to_csv(os.path.join(R, "f2", "resumen_tow.csv"), index=False, float_format="%.1f")
pd.set_option("display.width", 220)
print(res.round(1).to_string(index=False))

# figura
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import BoundaryNorm, ListedColormap
bordes = [0, 250, 2500, 5500, 8760]
cmap = ListedColormap(["#eaf2fb", "#9cc3e6", "#3b7fc0", "#0b3b73"])
norm = BoundaryNorm(bordes, cmap.N)
fig, axs = plt.subplots(1, 2, figsize=(11, 5), gridspec_kw={"width_ratios": [1.3, 0.45]})
for ax, (x0, x1, y0, y1, tit) in zip(axs, [(-81.5, -75.0, -5.2, 1.6, "Ecuador continental"),
                                          (-92.0, -89.0, -1.6, 0.8, "Galápagos")]):
    dat = np.where(tierra, tow, np.nan)
    pc = ax.pcolormesh(lon, lat, dat, cmap=cmap, norm=norm, shading="nearest")
    for an in anillos:
        ax.plot(an[:, 0], an[:, 1], color="#333333", lw=0.6)
    mar = tierra & (lsm < 0.5)  # celdas del país dominadas por mar: dato poco fiable
    ax.plot(LA0[mar] * 0 + LO0[mar], LA0[mar], "x", color="#e08a00", ms=4, mew=0.8)
    ax.set_xlim(x0, x1); ax.set_ylim(y0, y1); ax.set_aspect("equal")
    ax.set_title(tit, fontsize=10); ax.tick_params(labelsize=8)
est = pd.read_csv(os.path.join(AQUI, "..", "data", "micat_ecuador_1993_94.csv"))
for _, r in est.iterrows():
    ax = axs[1] if r.lon < -85 else axs[0]
    ax.plot(r.lon, r.lat, "o", ms=5, mfc="white", mec="black")
    ax.annotate(f"{r.estacion}\nmedido {int(r.TDH_h)} h", (r.lon, r.lat), fontsize=7,
                xytext=(4, 4), textcoords="offset points")
cb = fig.colorbar(pc, ax=axs, ticks=bordes, shrink=0.8)
cb.ax.set_yticklabels(["0", "250 (t2|t3)", "2500 (t3|t4)", "5500 (t4|t5)", "8760"], fontsize=8)
cb.set_label("Tiempo de humectación (h/año), media 2015-2024", fontsize=9)
fig.suptitle("Tiempo de humectación ISO 9223 (HR>80 % y T>0 °C), ERA5 0,25°. "
             "Puntos: estaciones MICAT 1993-94 (TDH medido). x: celda con más mar que tierra (poco fiable)", fontsize=9)
fig.savefig(os.path.join(R, "f2", "mapa_tow.png"), dpi=150, bbox_inches="tight")
print("figura: results/f2/mapa_tow.png")
