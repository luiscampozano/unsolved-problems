"""Figura 1 del paper de Newcomb (ES/EN). Curvas exactas de los teoremas D_alfa y UE_diferencia."""
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

S1, S2, INK, INK2, GRID = "#257de0", "#f47230", "#191919", "#666666", "#e6e6e6"
T = {
 "es": dict(a="(a) Dependencia D = (2α − 1)·z$_{AB}$·z$_B$", xa="z$_B$ = P(elegir solo B)", ya="D",
            l1="predictor perfecto (α = 1)", l2="α = 0,75", pura="elección pura:\nD = 0",
            b="(b) UE(B) − UE(AB) = 10$^6$·Δ − 1000", xb="Δ = w(b | B) − w(b | AB)", yb="dólares",
            cdt="CDT\n(Δ = 0)", umb="umbral Δ = 0,001", una="gana una caja", dos="ganan dos cajas"),
 "en": dict(a="(a) Dependence D = (2α − 1)·z$_{AB}$·z$_B$", xa="z$_B$ = P(choose only B)", ya="D",
            l1="perfect predictor (α = 1)", l2="α = 0.75", pura="pure choice:\nD = 0",
            b="(b) EU(B) − EU(AB) = 10$^6$·Δ − 1000", xb="Δ = w(b | B) − w(b | AB)", yb="dollars",
            cdt="CDT\n(Δ = 0)", umb="threshold Δ = 0.001", una="one box wins", dos="two boxes win"),
}
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 9, "axes.edgecolor": INK2,
                     "axes.labelcolor": INK, "xtick.color": INK2, "ytick.color": INK2})
for lang, t in T.items():
    fig, (A, B) = plt.subplots(1, 2, figsize=(7.2, 2.9))
    z = np.linspace(0, 1, 201)
    for al, col, lab in [(1, S1, t["l1"]), (0.75, S2, t["l2"])]:
        A.plot(z, (2 * al - 1) * (1 - z) * z, color=col, lw=1.6)
        A.text(0.5, (2 * al - 1) * 0.25 + 0.008, lab, color=INK, ha="center", va="bottom", fontsize=8)
    A.plot([0, 1], [0, 0], "o", color=S1, ms=6, mec="white", mew=1.5, zorder=3)
    for xe in (0, 1):
        A.annotate("", (xe, 0.002), (0.5, 0.035), arrowprops=dict(arrowstyle="-", color=INK2, lw=0.7))
    A.text(0.5, 0.04, t["pura"].replace("\n", " "), color=INK2, fontsize=8, ha="center", va="bottom")
    A.set_title(t["a"], fontsize=9, color=INK, loc="left"); A.set_xlabel(t["xa"]); A.set_ylabel(t["ya"])
    A.set_ylim(-0.01, 0.30); A.grid(axis="y", color=GRID, lw=0.6)
    d = np.linspace(-0.001, 0.004, 101)
    B.plot(d, 1e6 * d - 1000, color=S1, lw=1.6)
    B.axhline(0, color=INK2, lw=0.7); B.axvline(0.001, color=INK2, lw=0.7, ls="--")
    B.plot([0], [-1000], "o", color=S1, ms=6, mec="white", mew=1.5, zorder=3)
    B.text(0.00015, -1150, t["cdt"], color=INK, fontsize=8, va="top")
    B.text(0.00105, 2600, t["umb"], color=INK2, fontsize=8)
    B.text(0.0025, 600, t["una"], color=INK, fontsize=8); B.text(-0.0009, 400, t["dos"], color=INK, fontsize=8)
    B.set_title(t["b"], fontsize=9, color=INK, loc="left"); B.set_xlabel(t["xb"]); B.set_ylabel(t["yb"])
    B.set_ylim(-2400, 3200); B.grid(axis="y", color=GRID, lw=0.6)
    for ax in (A, B):
        ax.spines[["top", "right"]].set_visible(False)
    fig.tight_layout(); fig.savefig(f"fig1_{lang}.pdf"); fig.savefig(f"/tmp/fig1_{lang}.png", dpi=130)
print("ok")
