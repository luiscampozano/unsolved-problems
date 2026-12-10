"""Figuras vectoriales del paper (español e inglés), desde los resultados versionados.
Salida: papers/corrosividad-iso9223-ecuador/fig{1,2,3}_{es,en}.pdf
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
import pandas as pd
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import BoundaryNorm, ListedColormap
from era5_ncar import LAT, LON
from geo import mascara_ecuador

AQUI = os.path.dirname(__file__)
R = os.path.join(AQUI, "..", "results")
OUT = os.path.join(AQUI, "..", "..", "..", "papers", "corrosividad-iso9223-ecuador")
os.makedirs(OUT, exist_ok=True)
plt.rcParams.update({"font.size": 8, "font.family": "DejaVu Sans"})
T = {
 "es": dict(g_otros="MICAT otros países", g_mic="Ecuador MICAT 1993-94", g_pl="Ecuador Puerto López 2016-17 (1 transecto)",
            banda="banda ISO −33/+50 %", xl="Pérdida medida del primer año, acero (µm/año)", yl="Pérdida estimada por la FDR ISO 9223 (µm/año)",
            est="estación (NOAA ISD)", era="ERA5 0,25°", hora="hora local", hr="HR media (%)",
            tow="Tiempo de humectación (h/año), 2015-2024", cruza="la banda cruza un nivel τ"),
 "en": dict(g_otros="MICAT, other countries", g_mic="Ecuador MICAT 1993-94", g_pl="Ecuador Puerto López 2016-17 (1 transect)",
            banda="ISO band −33/+50 %", xl="Measured first-year loss, steel (µm/yr)", yl="Loss estimated by the ISO 9223 DRF (µm/yr)",
            est="station (NOAA ISD)", era="ERA5 0.25°", hora="local hour", hr="mean RH (%)",
            tow="Time of wetness (h/yr), 2015-2024", cruza="band crosses a τ level"),
}
d = pd.read_csv(os.path.join(R, "f11", "sintesis.csv"))
c = pd.read_csv(os.path.join(R, "f12", "ciclo_diario_2020.csv"))
z = np.load(os.path.join(R, "f13", "tow_mapa.npz"), allow_pickle=True)
m, anillos = mascara_ecuador(LAT, LON)
for lg, t in T.items():
    # Figura 1
    fig, ax = plt.subplots(figsize=(4.2, 4.0))
    sty = {"MICAT otros países": (t["g_otros"], dict(marker="o", mfc="none", mec="#9a9a9a", ms=4)),
           "Ecuador MICAT 1993-94": (t["g_mic"], dict(marker="s", mfc="#1f4e8c", mec="#1f4e8c", ms=5)),
           "Ecuador Puerto López 2016-17 (Cl placa seca)": (t["g_pl"], dict(marker="^", mfc="#c0582b", mec="#c0582b", ms=5))}
    xx = np.array([1, 1000])
    ax.fill_between(xx, xx * 0.67, xx * 1.5, color="#bbbbbb", alpha=0.3, lw=0, label=t["banda"])
    ax.plot(xx, xx, color="#444444", lw=0.8)
    for v in (1.3, 25, 50, 80, 200):
        ax.axvline(v, color="#e6e6e6", lw=0.6, zorder=0); ax.axhline(v, color="#e6e6e6", lw=0.6, zorder=0)
    for g, (lab, kw) in sty.items():
        s = d[d.grupo == g]
        ax.plot(s.medido, s.fdr, ls="none", label=f"{lab} (n={len(s)})", **kw)
    for _, r in d[d.grupo == "Ecuador MICAT 1993-94"].iterrows():
        ax.annotate(r.sitio, (r.medido, r.fdr), fontsize=6, xytext=(3, -8), textcoords="offset points")
    ax.set_xscale("log"); ax.set_yscale("log"); ax.set_xlim(3, 600); ax.set_ylim(3, 600)
    ax.set_xlabel(t["xl"]); ax.set_ylabel(t["yl"]); ax.legend(fontsize=6, loc="upper left")
    fig.savefig(os.path.join(OUT, f"fig1_{lg}.pdf"), bbox_inches="tight"); plt.close(fig)
    # Figura 2
    sitios = ["Quito (Tababela)", "Cuenca", "Latacunga", "Guayaquil", "Manta", "Salinas"]
    fig, axs = plt.subplots(2, 3, figsize=(6.6, 3.8), sharex=True, sharey=True)
    for ax, nom in zip(axs.ravel(), sitios):
        g = c[(c.sitio == nom) & (c.n >= 30)]
        ax.plot(g.hora_local, g.hr_isd, "-o", ms=2, lw=1, color="#1f4e8c", label=t["est"])
        ax.plot(g.hora_local, g.hr_era5, "-s", ms=2, lw=1, color="#c0582b", label=t["era"])
        ax.axhline(80, color="#999999", lw=0.6, ls="--"); ax.set_title(nom, fontsize=8)
        ax.set_ylim(40, 100); ax.set_xticks(range(0, 24, 6))
    axs[0, 0].legend(fontsize=6)
    for ax in axs[1]: ax.set_xlabel(t["hora"])
    for ax in axs[:, 0]: ax.set_ylabel(t["hr"])
    fig.savefig(os.path.join(OUT, f"fig2_{lg}.pdf"), bbox_inches="tight"); plt.close(fig)
    # Figura 3
    idx = z["idx"]
    G = np.full(LAT.size * LON.size, np.nan); G[idx] = z["moj"]; G = G.reshape(LAT.size, LON.size)
    from iso9223 import nivel_tow
    cr = np.array([nivel_tow(a) != nivel_tow(b) for a, b in zip(z["moj_bajo"], z["moj_alto"])])
    bordes = [0, 2500, 4000, 5500, 7000, 8760]
    cmap = ListedColormap(["#d6e6f5", "#9cc3e6", "#5a97cf", "#2a64a8", "#0b3b73"]); norm = BoundaryNorm(bordes, cmap.N)
    fig, ax = plt.subplots(figsize=(4.6, 4.3))
    pc = ax.pcolormesh(LON, LAT, G, cmap=cmap, norm=norm, shading="nearest", rasterized=True)
    ii, jj = np.unravel_index(idx[cr], (LAT.size, LON.size))
    ax.plot(LON[jj], LAT[ii], ".", color="#f2b134", ms=2.5, label=t["cruza"])
    for an in anillos:
        ax.plot(an[:, 0], an[:, 1], color="#333333", lw=0.4)
    ax.set_xlim(-81.3, -75.0); ax.set_ylim(-5.1, 1.6); ax.set_aspect("equal")
    cb = fig.colorbar(pc, ax=ax, ticks=bordes, shrink=0.8); cb.set_label(t["tow"])
    ax.legend(fontsize=6, loc="lower left")
    fig.savefig(os.path.join(OUT, f"fig3_{lg}.pdf"), bbox_inches="tight", dpi=200); plt.close(fig)
print("ok", sorted(os.listdir(OUT)))
