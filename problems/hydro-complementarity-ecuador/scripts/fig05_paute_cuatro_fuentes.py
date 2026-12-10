"""Figura 05 — Complejo Paute, año por año, cuatro fuentes independientes
expresadas como fracción de su propio promedio 2012–2022 (energía: 2017–2022,
años con el complejo completo) (1,0 = año normal):
  1) caudal publicado por CENACE (Paute natural = Mazar + Lateral Amaluza);
  2) lluvia CHIRPS sobre la cuenca real (HydroBASINS, F3d);
  3) caudal GloFAS corregido (F3b);
  4) energía publicada del complejo (F1d/F1f), que es proporcional al agua
     turbinada si la caída y la eficiencia no cambian (más el agua del embalse).
Si el caudal publicado se aparta de las otras tres a la vez, es una señal a
investigar (no prueba: cada fuente tiene sesgos propios, ver diario).
"""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import pandas as pd

BASE = Path(__file__).resolve().parents[1]
R = BASE / "results"
o = pd.read_csv(R / "caudal_mensual_maestra.csv"); o = o[o.central == "Paute natural"]
q = o.groupby("anio").q_m3s.mean()[o.groupby("anio").size() == 12]
ch = pd.read_csv(R / "chirps_cuencas_hb_mensual.csv"); ch = ch[ch.central == "Paute natural"].groupby("anio").lluvia_mm.sum()
g = pd.read_csv(R / "glofas_mensual_corregido.csv"); g = g[g.central == "Paute natural"].groupby("anio").q_glofas_corr.mean()
f2 = pd.read_csv(R / "f2v3_gemelo_anual.csv"); e = f2[f2.central == "Complejo Paute"].set_index("anio").gwh_cenace
d = pd.concat([q.rename("caudal CENACE"), ch.rename("lluvia CHIRPS"), g.rename("caudal GloFAS"),
               e.rename("energía publicada")], axis=1)
d.index = d.index.astype(int); d = d.sort_index().loc[2012:2025]
# energía: solo años con el complejo completo (Mazar + Molino + Sopladora, desde 2017);
# su "normal" es 2017–2022; las demás fuentes usan 2012–2022
d.loc[d.index < 2017, "energía publicada"] = float("nan")
base = d.loc[2012:2022].mean()
base["energía publicada"] = d.loc[2017:2022, "energía publicada"].mean()
r = d / base
r.to_csv(R / "fig05_paute_cuatro_fuentes.csv", float_format="%.3f")
COL = {"caudal CENACE": "#1757ac", "lluvia CHIRPS": "#00b894", "caudal GloFAS": "#f47230", "energía publicada": "#9c9c9c"}
MK = {"caudal CENACE": "o", "lluvia CHIRPS": "^", "caudal GloFAS": "s", "energía publicada": "D"}
fig, ax = plt.subplots(figsize=(9, 4.4))
ax.axhline(1, color="#c8c8c8", lw=1)
ax.axvspan(2021.5, 2024.5, color="#f2f2f2", zorder=0)
for c in r.columns:
    ax.plot(r.index, r[c], marker=MK[c], color=COL[c], lw=2.6 if c == "caudal CENACE" else 1.6, label=c)
ax.set_ylabel("fracción del promedio 2012–2022", color="#3d3d3d")
ax.set_title("Complejo Paute: ¿cuán seco fue cada año según cuatro fuentes independientes?", fontsize=10, color="#3d3d3d")
ax.legend(frameon=False, fontsize=8, ncol=4, loc="upper left")
for sp in ("top", "right"):
    ax.spines[sp].set_visible(False)
fig.text(0.01, 0.01, "Fondo gris: 2022–2024. Script: scripts/fig05_paute_cuatro_fuentes.py", fontsize=7, color="#9c9c9c")
fig.tight_layout(rect=(0, 0.03, 1, 1))
fig.savefig(R / "fig05_paute_cuatro_fuentes.png", dpi=150)
print(r.round(2).to_string())
