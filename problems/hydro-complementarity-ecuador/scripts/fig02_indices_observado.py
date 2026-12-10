"""Figura 02: índices de complementariedad con caudal observado (F4a).
Izquierda: correlación de los caudales mensuales (¿opuestas por temporada?).
Centro: correlación de anomalías (¿fallan juntas?).
Derecha: probabilidad de sequía en el Pacífico dado que la Amazonía está en
sequía (línea punteada = 0,20, lo esperado si fueran independientes).
Barras = intervalo de confianza del 90 % (bootstrap por años).
"""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import pandas as pd

BASE = Path(__file__).resolve().parents[1]
d = pd.read_csv(BASE / "results/f4a_pares.csv")
d["par"] = d.amazonia + "  ×  " + d.pacifico + "  (" + d.anios + ")"
d = d.iloc[::-1].reset_index(drop=True)
AZUL, GRIS, TXT = "#257de0", "#9c9c9c", "#3d3d3d"
fig, axs = plt.subplots(1, 3, figsize=(13, 4.6), sharey=True)
panel = [("r_crudo", "Correlación de caudales\n(< 0 = opuestas por temporada)", 0, (-1, 1)),
         ("r_anom", "Correlación de anomalías\n(> 0 = los meses malos coinciden)", 0, (-1, 1)),
         ("p_P_dado_A", "P(Pacífico en sequía | Amazonía en sequía)\n(0,20 = independientes)", 0.2, (0, 1))]
for ax, (k, titulo, ref, lim) in zip(axs, panel):
    y = range(len(d))
    ax.axvline(ref, color=GRIS, lw=1, ls="--" if ref else "-")
    ax.hlines(y, d[k + "_ic05"], d[k + "_ic95"], color=AZUL, lw=2)
    ax.plot(d[k], y, "o", color=AZUL, ms=6)
    ax.set_xlim(*lim); ax.set_title(titulo, fontsize=9, color=TXT)
    ax.tick_params(colors=TXT, labelsize=8)
    for sp in ("top", "right"):
        ax.spines[sp].set_visible(False)
axs[0].set_yticks(range(len(d)), d.par, fontsize=8)
fig.suptitle("Complementariedad Amazonía–Pacífico con caudal observado (CENACE). Barras: IC 90 % por bootstrap de años",
             fontsize=10, color=TXT)
fig.text(0.01, 0.01, "Script: scripts/f4a_indices_observado.py y fig02_indices_observado.py. Sequía = mes en el 20 % más bajo de su mes calendario.",
         fontsize=7, color=GRIS)
fig.tight_layout(rect=(0, 0.03, 1, 0.93))
fig.savefig(BASE / "results/fig02_indices_observado.png", dpi=150)
