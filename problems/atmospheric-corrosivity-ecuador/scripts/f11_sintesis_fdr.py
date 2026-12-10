"""F11: síntesis de la prueba de la FDR del acero (ISO 9223, ec. 1):
  - Ecuador MICAT 1993-94 (5 estaciones, todo medido; F3 prueba A);
  - Ecuador Puerto López 2016-17 (6 sitios de tierra firme; cloruros por placa
    seca, caso A, y equivalente de candela x2,40, caso B; Pd = 1,5 supuesto; F10);
  - MICAT de otros países (54 filas-año, Chico et al. 2017; F5).
Salidas: results/f11/sintesis.csv y results/f11/fdr_vs_medido.png
"""
import os, math
import numpy as np
import pandas as pd

AQUI = os.path.dirname(__file__)
R = os.path.join(AQUI, "..", "results")
f3 = pd.read_csv(os.path.join(R, "f3", "validacion_micat.csv"))
f10 = pd.read_csv(os.path.join(R, "f10", "fdr_puerto_lopez.csv"))
f5 = pd.read_csv(os.path.join(R, "f5", "contexto_micat.csv"))
CATS = ["C1", "C2", "C3", "C4", "C5", "CX"]
g = []
g.append(pd.DataFrame(dict(grupo="Ecuador MICAT 1993-94", sitio=f3.estacion, medido=f3.acero_med, fdr=f3.acero_A,
                           cat_med=f3.cat_acero_med, cat_fdr=f3.cat_acero_A)))
for caso, et in (("A placa seca", "Ecuador Puerto López 2016-17 (Cl placa seca)"), ("B candela equiv.", "Ecuador Puerto López 2016-17 (Cl x2,40)")):
    s = f10[(f10.Pd == 1.5) & (f10.caso == caso) & (f10.distancia_m > 0)]
    g.append(pd.DataFrame(dict(grupo=et, sitio=s.oes, medido=s.acero_med, fdr=s.acero_FDR, cat_med=s.cat_med, cat_fdr=s.cat_FDR)))
g.append(pd.DataFrame(dict(grupo="MICAT otros países", sitio=f5.codigo, medido=f5.acero_1a_um, fdr=f5.est, cat_med=f5.cat_med, cat_fdr=f5.cat_est)))
d = pd.concat(g, ignore_index=True)
d["ln_razon"] = np.log(d.fdr / d.medido)
d["dif_cat"] = [CATS.index(b) - CATS.index(a) for a, b in zip(d.cat_med, d.cat_fdr)]
os.makedirs(os.path.join(R, "f11"), exist_ok=True)
d.to_csv(os.path.join(R, "f11", "sintesis.csv"), index=False, float_format="%.4g")
res = d.groupby("grupo").agg(n=("sitio", "count"), razon_media_geom=("ln_razon", lambda s: math.exp(s.mean())),
                             sd_ln=("ln_razon", "std"), aciertos=("dif_cat", lambda s: int((s == 0).sum())),
                             fdr_baja=("dif_cat", lambda s: int((s < 0).sum())), fdr_sube=("dif_cat", lambda s: int((s > 0).sum())),
                             error_2_o_mas_categorias=("dif_cat", lambda s: int((s.abs() >= 2).sum()))).reset_index()
pd.set_option("display.width", 200)
print(res.round(2).to_string(index=False))
ec = d[d.grupo.isin(["Ecuador MICAT 1993-94", "Ecuador Puerto López 2016-17 (Cl placa seca)"])]
print(f"Por localidades independientes: MICAT 4/5 aciertos + Puerto López 0/1 transecto = 4/6")
for g, s_ in d.groupby("grupo"):
    print(f"  {g}: mediana del error |ln razón| = factor {math.exp(s_.ln_razon.abs().median()):.2f}; "
          f"fracción con error > factor 2: {(s_.ln_razon.abs() > math.log(2)).mean():.2f}")
print(f"Ecuador (MICAT + Puerto López caso A): n={len(ec)}, aciertos {int((ec.dif_cat == 0).sum())}, "
      f"FDR baja {int((ec.dif_cat < 0).sum())}, sube {int((ec.dif_cat > 0).sum())}, "
      f"fracción con |ln razón| > ln 2: {(ec.ln_razon.abs() > math.log(2)).mean():.2f}")

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
fig, ax = plt.subplots(figsize=(6, 5.6))
est = {"MICAT otros países": dict(marker="o", mfc="none", mec="#9a9a9a", ms=5),
       "Ecuador MICAT 1993-94": dict(marker="s", mfc="#1f4e8c", mec="#1f4e8c", ms=7),
       "Ecuador Puerto López 2016-17 (Cl placa seca)": dict(marker="^", mfc="#c0582b", mec="#c0582b", ms=7)}
for grp, kw in est.items():
    s = d[d.grupo == grp]
    ax.plot(s.medido, s.fdr, ls="none", label=f"{grp} (n={len(s)})", **kw)
for _, r in d[d.grupo == "Ecuador MICAT 1993-94"].iterrows():
    ax.annotate(r.sitio, (r.medido, r.fdr), fontsize=7, xytext=(4, -9), textcoords="offset points")
lim = [1.3, 25, 50, 80, 200]
for v in lim:
    ax.axvline(v, color="#e3e3e3", lw=0.7, zorder=0); ax.axhline(v, color="#e3e3e3", lw=0.7, zorder=0)
xx = np.array([1, 1000])
ax.plot(xx, xx, color="#444444", lw=0.9)
ax.fill_between(xx, xx * 0.67, xx * 1.5, color="#bbbbbb", alpha=0.25, lw=0, label="banda ISO -33/+50 %")
ax.set_xscale("log"); ax.set_yscale("log"); ax.set_xlim(3, 600); ax.set_ylim(3, 600)
ax.set_xlabel("Pérdida medida del primer año, acero (µm/año)"); ax.set_ylabel("Pérdida estimada por la FDR ISO 9223 (µm/año)")
ax.set_title("FDR del acero frente a lo medido (líneas grises: límites C1-C5)", fontsize=9)
ax.legend(fontsize=7, loc="upper left")
fig.savefig(os.path.join(R, "f11", "fdr_vs_medido.png"), dpi=150, bbox_inches="tight")
