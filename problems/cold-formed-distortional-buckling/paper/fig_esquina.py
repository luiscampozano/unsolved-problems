"""Figura del borrador: pérdida de resistencia distorsional en la peor esquina de tolerancias
NTE INEN 1623, por perfil (compresión: results/f3/actions; flexión: results/f3m/actions).
Solo perfiles donde el distorsional controla en el nominal. Salida: paper/fig_esquina_{es,en}.png"""
import glob
import os

import matplotlib
import pandas as pd

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

AQUI = os.path.dirname(os.path.abspath(__file__))
R = os.path.join(AQUI, "..", "results")


def datos(esq, sens):
    e = pd.concat([pd.read_csv(f) for f in glob.glob(os.path.join(R, esq, "actions", "esquina_shard*.csv"))])
    s = pd.concat([pd.read_csv(f) for f in glob.glob(os.path.join(R, sens, "actions", "sens_shard*.csv"))])
    n = s[s.variante == "nominal"].set_index("designacion")
    e = e.join((n.Pnd_Lmano_N / n.Py_N).rename("r"), on="designacion")
    return e[e.r < 1.0].sort_values("Pnd_esq_rel")  # mismo criterio que resumen_estadisticas.py


AZUL, TXT, TXT2 = "#257de0", "#191919", "#666666"
for idioma in ("es", "en"):
    t = {"es": ("Compresión pura ({n} perfiles)", "Flexión, eje fuerte ({n} perfiles)",
                "Resistencia DSM distorsional en la peor esquina / nominal",
                "Perfiles G de la NTE INEN 1623 donde controla el pandeo distorsional"),
         "en": ("Pure compression ({n} sections)", "Major-axis bending ({n} sections)",
                "DSM distortional strength at the worst tolerance corner / nominal",
                "NTE INEN 1623 G sections governed by distortional buckling")}[idioma]
    fig, axs = plt.subplots(1, 2, figsize=(10, 4.2), sharey=True)
    for ax, (esq, sens), tit in zip(axs, (("f3", "f2"), ("f3m", "f2m")), t[:2]):
        d = datos(esq, sens)
        x = range(len(d))
        ax.plot(x, d.Pnd_esq_rel, "o", color=AZUL, ms=5, mec="white", mew=0.8)
        ax.annotate(f"{d.designacion.iloc[0]}: {d.Pnd_esq_rel.iloc[0]:.3f}", (0, d.Pnd_esq_rel.iloc[0]),
                    xytext=(8, -14), textcoords="offset points", fontsize=8, color=TXT2)
        ax.set_title(tit.format(n=len(d)), fontsize=10, color=TXT)
        ax.set_xticks([])
        ax.set_xlabel({"es": "perfiles ordenados de peor a mejor", "en": "sections sorted worst to best"}[idioma], fontsize=8, color=TXT2)
        ax.set_ylim(0.8, 1.0)
        ax.grid(axis="y", color="#e5e5e5", lw=0.8)
        for s_ in ("top", "right", "bottom"):
            ax.spines[s_].set_visible(False)
    axs[0].set_ylabel(t[2], fontsize=8.5, color=TXT)
    fig.suptitle(t[3], fontsize=11, color=TXT)
    fig.tight_layout()
    fig.savefig(os.path.join(AQUI, f"fig_esquina_{idioma}.png"), dpi=160)
    fig.savefig(os.path.join(AQUI, f"fig_esquina_{idioma}.pdf"))
print("listo")
