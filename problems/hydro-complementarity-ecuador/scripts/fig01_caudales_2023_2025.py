"""Figura 01 (descriptiva, sin modelo): caudal mensual observado 2023–2025 de
cada central, como fracción de su promedio de ese mismo mes en 2012–2022.
1,0 = mes normal; 0,5 = la mitad de lo normal. Datos: serie maestra (F1c).
Solo describe los datos publicados; no es un resultado de complementariedad.
"""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import pandas as pd

BASE = Path(__file__).resolve().parents[1]
q = pd.read_csv(BASE / "results/caudal_mensual_maestra.csv")
PANELES = [("Vertiente amazónica", ["Paute natural", "Coca Codo Sinclair", "Agoyán", "Delsitanisagua"]),
           ("Vertiente del Pacífico", ["Daule-Peripa", "Minas San Francisco"])]
AZUL, GRIS, TXT = "#257de0", "#9c9c9c", "#3d3d3d"

fig, axs = plt.subplots(2, 4, figsize=(13, 5.6), sharey=True)
for fila, (titulo, centrales) in enumerate(PANELES):
    for j in range(4):
        ax = axs[fila, j]
        if j >= len(centrales):
            ax.axis("off"); continue
        c = centrales[j]
        s = q[q.central == c]
        clim = s[(s.anio >= 2012) & (s.anio <= 2022)].groupby("mes").q_m3s.mean()
        v = s[s.anio.between(2023, 2025)].copy()
        v["r"] = v.q_m3s / v.mes.map(clim)
        v["t"] = v.anio + (v.mes - 0.5) / 12
        n_clim = s[(s.anio >= 2012) & (s.anio <= 2022)].anio.nunique()
        ax.axhline(1, color=GRIS, lw=1)
        ax.axvspan(2024, 2025, color="#f2f2f2", zorder=0)
        ax.plot(v.t, v.r, color=AZUL, lw=2, marker="o", ms=3)
        ax.set_title(f"{c}\n(normal = {n_clim} años)", fontsize=9, color=TXT)
        ax.set_xlim(2023, 2026); ax.set_xticks([2023.5, 2024.5, 2025.5], ["2023", "2024", "2025"])
        ax.tick_params(colors=TXT, labelsize=8)
        for sp in ("top", "right"):
            ax.spines[sp].set_visible(False)
        if v.empty:
            ax.text(2024.5, 1, "sin dato publicado\n2024–2025", ha="center", fontsize=8, color=TXT)
    axs[fila, 0].set_ylabel(f"{titulo}\nQ / Q normal del mes", fontsize=9, color=TXT)
fig.suptitle("Caudal mensual observado frente a lo normal del mismo mes (2012–2022). Fondo gris: 2024",
             fontsize=10, color=TXT)
fig.text(0.01, 0.01, "Fuente: informes anuales CENACE 2012–2025; Sterl et al. 2026 (Zenodo) solo donde CENACE no publica. "
         "Script: scripts/fig01_caudales_2023_2025.py", fontsize=7, color=GRIS)
fig.tight_layout(rect=(0, 0.03, 1, 0.95))
out = BASE / "results/fig01_caudales_2023_2025.png"
fig.savefig(out, dpi=150)
print(out)
