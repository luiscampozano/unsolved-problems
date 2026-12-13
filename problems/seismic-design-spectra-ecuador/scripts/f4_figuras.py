"""Figuras del paper a partir de results/*.csv (no recalcula nada)."""
import os
import numpy as np
import pandas as pd
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
R = os.path.join(BASE, "results"); F = os.path.join(BASE, "figuras"); os.makedirs(F, exist_ok=True)
plt.rcParams.update({"font.size": 9, "figure.dpi": 150})
PER = {"PGA": 0.01, **{f"SA({t})": t for t in [0.05, 0.1, 0.2, 0.3, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0]}}

s3 = pd.read_csv(os.path.join(R, "f3_s3_residuos.csv"))
for tp in ["interfase", "intraplaca"]:
    fig, ax = plt.subplots(figsize=(8.0, 3.6))
    for g, sub in s3[s3.tipo == tp].groupby("gmpe"):
        sub = sub.assign(T=sub.imt.map(PER)).sort_values("T")
        ls = "--" if sub.grupo.iloc[0] == "era_nec" else "-"
        ax.plot(sub["T"], sub.sesgo, ls, marker="o", ms=3, label=g)
    ax.axhline(0, color="k", lw=0.8); ax.set_xscale("log")
    ax.set_xlabel("Periodo T (s); PGA en 0,01 s"); ax.set_ylabel("Sesgo medio ln(obs/pred)")
    ax.set_title(f"Residuos medios, sismos de {tp} (registros verificables)")
    ax.legend(fontsize=6, loc="center left", bbox_to_anchor=(1.01, 0.5)); fig.tight_layout()
    fig.savefig(os.path.join(F, f"fig_residuos_{tp}.png")); plt.close(fig)

s1 = pd.read_csv(os.path.join(R, "f3_s1_nec.csv"))
fig, ax = plt.subplots(figsize=(6.3, 3.4))
for ver, c, lab in [(True, "C0", "verificables (IU.OTAV)"), (False, "C3", "no verificables (red EC, metadatos dudosos)")]:
    sub = s1[(s1.suelo == "pendiente") & (s1.verificable == ver)]
    ax.scatter(sub["T"] * np.exp(np.random.default_rng(1).normal(0, 0.05, len(sub))), sub.R, s=6, c=c, alpha=0.6, label=lab)
ax.axhline(1, color="k", lw=0.8); ax.set_xscale("log"); ax.set_yscale("log")
ax.set_xlabel("Periodo T (s)"); ax.set_ylabel("Sa registrado / Sa de diseño NEC-15")
ax.set_title("Registros públicos frente al espectro de diseño del sitio"); ax.legend(fontsize=7)
fig.tight_layout(); fig.savefig(os.path.join(F, "fig_s1_razon_nec.png")); plt.close(fig)

s2 = pd.read_csv(os.path.join(R, "f3_s2_forma.csv"))
fig, ax = plt.subplots(figsize=(5, 3.2))
regs = ["costa", "sierra", "oriente"]
ax.boxplot([s2[s2.region == r].rho_obs for r in regs], tick_labels=regs)
for i, r in enumerate(regs, 1):
    ax.plot([i - 0.3, i + 0.3], [s2[s2.region == r].eta_nec.iloc[0]] * 2, "r-", lw=2)
ax.set_ylabel("Sa(0,1 s) / PGA"); ax.set_title("Forma espectral observada (cajas) y η de la NEC (rojo)")
fig.tight_layout(); fig.savefig(os.path.join(F, "fig_s2_eta.png")); plt.close(fig)
print("figuras listas:", sorted(os.listdir(F)))
