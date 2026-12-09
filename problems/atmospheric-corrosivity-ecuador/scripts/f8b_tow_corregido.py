"""F8b: tiempo de humectación corregido con estaciones, y su validación.

Corrección (de F7e) [SUPUESTO elegido por la validación dejando uno fuera]:
  - Sierra: HR_corr = HR_ERA5 - D, con D = mediana del sesgo (ERA5 - ISD) de las
    estaciones de la sierra (en la validación: sin las de la misma celda).
  - Costa, Oriente, Galápagos: sin corrección (ningún modelo bajó el error).
TOW(D) se calcula desde los histogramas horarios de F8a: horas con HR - D > 80 %
y T > 0 (interpolación lineal dentro del bin de 0,5 %).
Banda: D +- MAE de la validación de F7e para la región (con M0 o M1 según corresponda).
Validación:
  (a) estaciones ISD con TOW medido (F7d, 2015-2024);
  (b) estaciones MICAT 1993-1994 (TDH de la tesis), con histogramas de 1993-94.
Salidas: results/f8/tow_corregido_2015_2024.npz, results/f8/validacion_tow.csv,
results/f8/mapa_tow_corregido.png
"""
import sys, os, glob, math
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
import pandas as pd
from era5_ncar import LAT, LON
from geo import mascara_ecuador, celda, region
from iso9223 import nivel_tow

AQUI = os.path.dirname(__file__)
R = os.path.join(AQUI, "..", "results")
inv = np.load(os.path.join(AQUI, "..", "data", "era5_invariantes.npz"))
e = pd.read_csv(os.path.join(R, "f7e", "sesgo_loo.csv"))
res = pd.read_csv(os.path.join(R, "f7e", "resumen_modelos.csv"))
MAE = {"Sierra": float(res[(res.region == "Sierra") & (res.modelo == "M1")].MAE.iloc[0])}
for reg in ("Costa", "Oriente", "Galapagos"):
    MAE[reg] = float(res[(res.region == reg) & (res.modelo == "M0")].MAE.iloc[0])


def hist_periodo(anios):
    """Suma los histogramas mensuales de F8a de los años dados."""
    acc, idx, n = None, None, 0
    for y in anios:
        for f in sorted(glob.glob(os.path.join(R, "f8a", f"{y}*.npz"))):
            z = np.load(f)
            h = z["h"].astype(np.int64)
            acc = h if acc is None else acc + h
            idx = z["idx"]; n += int(z["nh"])
    assert n > 0, "faltan histogramas de F8a"
    return idx, acc, n


def tow_desde_hist(h, D, nhoras):
    """Horas/año con HR - D > 80 (bins de 0,5 %), normalizado a 8760 h."""
    u = (80.0 + D) / 0.5  # índice continuo del umbral
    k = int(np.floor(u)); f = u - k
    if k >= 200:
        return np.zeros(h.shape[0])
    if k < 0:
        return h.sum(1) * 8760.0 / nhoras
    cuenta = h[:, k + 1:].sum(1) + (1 - f) * h[:, k]
    return cuenta * 8760.0 / nhoras


D_sierra = float(e[e.region == "Sierra"].sesgo.median())
idx, H, nh = hist_periodo(range(2015, 2025))
ii, jj = np.unravel_index(idx, (LAT.size, LON.size))
reg_c = np.array([region(LAT[i], LON[j], inv["z_m"][i, j]) for i, j in zip(ii, jj)])
D_c = np.where(reg_c == "Sierra", D_sierra, 0.0)
mae_c = np.array([MAE[r] for r in reg_c])
tow0 = tow_desde_hist(H, 0.0, nh)
towc = np.array([tow_desde_hist(H[k:k+1], D_c[k], nh)[0] for k in range(idx.size)])
tow_lo = np.array([tow_desde_hist(H[k:k+1], D_c[k] + mae_c[k], nh)[0] for k in range(idx.size)])
tow_hi = np.array([tow_desde_hist(H[k:k+1], D_c[k] - mae_c[k], nh)[0] for k in range(idx.size)])
os.makedirs(os.path.join(R, "f8"), exist_ok=True)
np.savez_compressed(os.path.join(R, "f8", "tow_corregido_2015_2024.npz"), idx=idx, region=reg_c, D=D_c,
                    tow_era5=tow0, tow_corr=towc, tow_corr_bajo=tow_lo, tow_corr_alto=tow_hi)
print(f"D sierra = {D_sierra:.2f} pts de HR; MAE por región: " + ", ".join(f"{k} {v:.2f}" for k, v in MAE.items()))

# --- validación (a): estaciones ISD con TOW medido (F7d) ---
t7 = pd.read_csv(os.path.join(R, "f7", "tow_estratificado_estaciones.csv"), dtype={"usaf": str, "wban": str})
filas = []
pos = {v: k for k, v in enumerate(idx)}
for _, s in t7.iterrows():
    if s.nombre == "GENERAL RIVADENEIRA":
        continue
    i, j = celda(s.lat, s.lon, LAT, LON, inv["lsm"]); k = pos[i * LON.size + j]
    reg = region(s.lat, s.lon, s.elev)
    otras = e[(e.region == "Sierra") & ~((e.era5_lat.round(2) == round(LAT[i], 2)) & (e.era5_lon.round(2) == round(LON[j], 2)))]
    D = float(otras.sesgo.median()) if reg == "Sierra" else 0.0
    filas.append(dict(conjunto="ISD 2015-2024", sitio=s.nombre, region=reg, medido=s.TOW_isd,
                      era5=tow_desde_hist(H[k:k+1], 0.0, nh)[0], corregido=tow_desde_hist(H[k:k+1], D, nh)[0],
                      banda_baja=tow_desde_hist(H[k:k+1], D + MAE[reg], nh)[0], banda_alta=tow_desde_hist(H[k:k+1], D - MAE[reg], nh)[0]))
# --- validación (b): MICAT 1993-1994 ---
idx2, H2, nh2 = hist_periodo([1993, 1994])
pos2 = {v: k for k, v in enumerate(idx2)}
mi = pd.read_csv(os.path.join(AQUI, "..", "data", "micat_ecuador_1993_94.csv"))
for _, s in mi.iterrows():
    i, j = celda(s.lat, s.lon, LAT, LON, inv["lsm"]); k = pos2[i * LON.size + j]
    reg = region(s.lat, s.lon, s.alt_m)
    otras = e[(e.region == "Sierra") & ~((e.era5_lat.round(2) == round(LAT[i], 2)) & (e.era5_lon.round(2) == round(LON[j], 2)))]
    D = float(otras.sesgo.median()) if reg == "Sierra" else 0.0
    filas.append(dict(conjunto="MICAT 1993-1994", sitio=s.estacion, region=reg, medido=s.TDH_h,
                      era5=tow_desde_hist(H2[k:k+1], 0.0, nh2)[0], corregido=tow_desde_hist(H2[k:k+1], D, nh2)[0],
                      banda_baja=tow_desde_hist(H2[k:k+1], D + MAE[reg], nh2)[0], banda_alta=tow_desde_hist(H2[k:k+1], D - MAE[reg], nh2)[0]))
v = pd.DataFrame(filas)
v["dentro_banda"] = (v.medido >= v.banda_baja) & (v.medido <= v.banda_alta)
v["nivel_medido"] = [nivel_tow(a) for a in v.medido]; v["nivel_corr"] = [nivel_tow(a) for a in v.corregido]
v["nivel_era5"] = [nivel_tow(a) for a in v.era5]
v.to_csv(os.path.join(R, "f8", "validacion_tow.csv"), index=False, float_format="%.4g")
pd.set_option("display.width", 220)
print(v.round(0).to_string(index=False))
for c in ("era5", "corregido"):
    print(f"{c}: error absoluto medio {np.mean(np.abs(v[c] - v.medido)):.0f} h; nivel tau igual {int((v['nivel_' + ('era5' if c == 'era5' else 'corr')] == v.nivel_medido).sum())}/{len(v)}")
print("medido dentro de la banda corregida:", int(v.dentro_banda.sum()), "/", len(v))

# resumen por región (celdas del país)
m, anillos = mascara_ecuador(LAT, LON)
en_pais = m.ravel()[idx]
tab = pd.DataFrame(dict(region=reg_c, era5=tow0, corr=towc, bajo=tow_lo, alto=tow_hi))[en_pais]
print(tab.groupby("region").median().round(0).to_string())
tab.groupby("region").median().to_csv(os.path.join(R, "f8", "tow_corregido_mediana_region.csv"), float_format="%.0f")

# figura
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import BoundaryNorm, ListedColormap
grid = np.full(LAT.size * LON.size, np.nan); grid[idx[en_pais]] = towc[en_pais]; grid = grid.reshape(LAT.size, LON.size)
ancho = np.full(LAT.size * LON.size, np.nan); ancho[idx[en_pais]] = (tow_hi - tow_lo)[en_pais]; ancho = ancho.reshape(LAT.size, LON.size)
bordes = [0, 250, 2500, 5500, 8760]
cmap = ListedColormap(["#eaf2fb", "#9cc3e6", "#3b7fc0", "#0b3b73"]); norm = BoundaryNorm(bordes, cmap.N)
fig, axs = plt.subplots(1, 2, figsize=(11, 5.2))
for ax, dat, tit in ((axs[0], grid, "TOW corregido (h/año), 2015-2024"), (axs[1], ancho, "Ancho de la banda de incertidumbre (h/año)")):
    if ax is axs[0]:
        pc = ax.pcolormesh(LON, LAT, dat, cmap=cmap, norm=norm, shading="nearest")
        cb = fig.colorbar(pc, ax=ax, ticks=bordes, shrink=0.75); cb.ax.set_yticklabels(["0", "250", "2500 (t3|t4)", "5500 (t4|t5)", "8760"], fontsize=7)
    else:
        pc = ax.pcolormesh(LON, LAT, dat, cmap="Greys", vmin=0, vmax=4000, shading="nearest")
        fig.colorbar(pc, ax=ax, shrink=0.75)
    for an in anillos:
        ax.plot(an[:, 0], an[:, 1], color="#333333", lw=0.5)
    ax.set_xlim(-81.3, -75.0); ax.set_ylim(-5.1, 1.6); ax.set_aspect("equal"); ax.set_title(tit, fontsize=9); ax.tick_params(labelsize=7)
fig.suptitle("ERA5 0,25° corregido con estaciones NOAA ISD (solo sierra). Galápagos no se muestra: celdas dominadas por mar.", fontsize=8)
fig.savefig(os.path.join(R, "f8", "mapa_tow_corregido.png"), dpi=150, bbox_inches="tight")
