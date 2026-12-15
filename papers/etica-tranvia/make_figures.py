"""Figura 1 del paper del tranvía (ES/EN): veredictos que fuerza cada principio en cada caso,
lectura L1=no, L2=no, L3=sí, L4=no, L5=no (la buena para DDE, DTE y PPH). Datos: resultados/f3b_implica.json."""
import json, os, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
AQUI = os.path.dirname(os.path.abspath(__file__))
d = json.load(open(os.path.join(AQUI, "..", "..", "problems", "ethics-trolley", "resultados", "f3b_implica.json")))
L = "L1nL2nL3sL4nL5n"
CASOS = ["conductor", "desvio", "lazo", "lazoPiedra", "puente", "trasplante", "lazoAvalancha", "trampilla", "camion", "desprendimiento", "plataforma", "tresOpciones"]
PRIN = ["DESVIO", "DDE", "DTE", "PPH", "MEDIO", "DDA", "NOIMPONER", "MISMA", "FUERZA", "CONS"]
T = {"es": dict(casos=["conductor", "desvío", "lazo", "lazo+piedra", "puente", "trasplante", "lazo+avalancha", "trampilla", "camión", "desprendim.", "plataforma", "tres opc."],
                prin=["Desvío (Thomson 1985)", "Doble efecto", "Triple efecto", "Daño permisible (Kamm)", "Mero medio", "Hacer/permitir (Foot)", "No imponer (Thomson 2008)", "Misma amenaza", "Fuerza × intención", "Consecuencialismo"],
                grupo1="casos con intuición registrada", grupo2="casos sin datos de encuesta", leg="P = permitido   F = prohibido   — = el principio no lo decide"),
     "en": dict(casos=["driver", "switch", "loop", "loop+stone", "footbridge", "transplant", "loop+avalanche", "trapdoor", "truck", "rockslide", "platform", "three opt."],
                prin=["Redirection (Thomson 1985)", "Double effect", "Triple effect", "Permissible harm (Kamm)", "Mere means", "Doing/allowing (Foot)", "No imposing (Thomson 2008)", "Same threat", "Force × intention", "Consequentialism"],
                grupo1="cases with a recorded intuition", grupo2="cases without survey data", leg="P = permissible   F = forbidden   — = not decided by the principle")}
COL = {"P": "#257de0", "F": "#f47230", "—": "#ececec"}
for lang, t in T.items():
    fig, ax = plt.subplots(figsize=(7.4, 4.3))
    for i, X in enumerate(PRIN):
        for j, c in enumerate(CASOS):
            v = d[L][X]["veredictos"][c]
            ax.add_patch(Rectangle((j + 0.04, -i - 0.96), 0.92, 0.92, color=COL[v], lw=0))
            ax.text(j + 0.5, -i - 0.5, v, ha="center", va="center", fontsize=8,
                    color="white" if v != "—" else "#666666", fontweight="bold" if v != "—" else "normal")
    ax.set_xlim(0, len(CASOS)); ax.set_ylim(-len(PRIN), 1.1)
    ax.set_xticks([j + 0.5 for j in range(len(CASOS))]); ax.set_xticklabels(t["casos"], rotation=40, ha="right", fontsize=8)
    ax.set_yticks([-i - 0.5 for i in range(len(PRIN))]); ax.set_yticklabels(t["prin"], fontsize=8)
    ax.tick_params(length=0); [s.set_visible(False) for s in ax.spines.values()]
    ax.axvline(6, color="#191919", lw=1.2)
    ax.axhline(-4, color="#191919", lw=0.8, ls="--")
    ax.text(3, 0.35, t["grupo1"], ha="center", fontsize=8, color="#191919")
    ax.text(9, 0.35, t["grupo2"], ha="center", fontsize=8, color="#191919")
    fig.text(0.5, 0.005, t["leg"], ha="center", fontsize=7.5, color="#666666")
    fig.tight_layout(rect=(0, 0.03, 1, 1)); fig.savefig(os.path.join(AQUI, f"fig1_{lang}.pdf")); fig.savefig(f"/tmp/tfig_{lang}.png", dpi=120)
print("ok")
