"""Figura 04 — ¿Está subestimado el caudal publicado del Paute en 2022–2024?
Dos "testigos" independientes, comparados año a año con el caudal publicado
por CENACE (Paute natural = Mazar + Lateral Amaluza):
  1) Energía: energía publicada del Complejo Paute / energía que predice el
     gemelo F2 v3 con ese caudal (1,0 = el caudal "explica" la energía).
  2) GloFAS: caudal GloFAS corregido / caudal publicado (1,0 = coinciden).
Si ambos suben a la vez por encima de 1, hay dos señales independientes de
que el caudal publicado quedó bajo en esos años (HIPÓTESIS, no conclusión:
cada testigo tiene sus propios sesgos; ver diario).
"""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import pandas as pd

BASE = Path(__file__).resolve().parents[1]
R = BASE / "results"
f2 = pd.read_csv(R / "f2v3_gemelo_anual.csv")
e = f2[f2.central == "Complejo Paute"].set_index("anio")
e = (e.gwh_cenace / e.gwh_modelo).rename("energia")
g = pd.read_csv(R / "glofas_mensual_corregido.csv"); o = pd.read_csv(R / "caudal_mensual_maestra.csv")
j = g[g.central == "Paute natural"].merge(o[o.central == "Paute natural"], on=["anio", "mes"])
gl = j.groupby("anio").apply(lambda x: x.q_glofas_corr.sum() / x.q_m3s.sum(), include_groups=False).rename("glofas")
d = pd.concat([e, gl], axis=1)
d.index = d.index.astype(int)
d = d.sort_index().loc[2012:2025]
d.to_csv(R / "fig04_paute_testigos.csv", float_format="%.3f")
AZUL, NAR, GRIS, TXT = "#257de0", "#f47230", "#9c9c9c", "#3d3d3d"
fig, ax = plt.subplots(figsize=(8, 4.2))
ax.axhline(1, color=GRIS, lw=1)
ax.axvspan(2021.5, 2024.5, color="#f2f2f2", zorder=0)
ax.plot(d.index, d.energia, "o-", color=AZUL, lw=2, label="Energía publicada / energía del gemelo")
ax.plot(d.index, d.glofas, "s-", color=NAR, lw=2, label="Caudal GloFAS / caudal publicado")
for y, v in d.energia.dropna().items():
    ax.annotate(f"{v:.2f}", (y, v), textcoords="offset points", xytext=(0, 7), ha="center", fontsize=7, color=AZUL)
ax.set_ylabel("cociente (1 = coinciden)", color=TXT)
ax.set_title("Complejo Paute: dos testigos independientes frente al caudal publicado", fontsize=10, color=TXT)
ax.legend(frameon=False, fontsize=8, loc="upper left")
for sp in ("top", "right"):
    ax.spines[sp].set_visible(False)
fig.text(0.01, 0.01, "Fondo gris: 2022–2024. Scripts: f2v3_gemelo_anual.py, f3b_glofas_seleccion.py, fig04_paute_dos_testigos.py",
         fontsize=7, color=GRIS)
fig.tight_layout(rect=(0, 0.03, 1, 1))
fig.savefig(R / "fig04_paute_dos_testigos.png", dpi=150)
print(d.round(2).to_string())
