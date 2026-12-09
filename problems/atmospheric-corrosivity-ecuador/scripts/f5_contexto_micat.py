"""F5: ¿el error de la FDR ISO 9223 (acero) en el Ecuador es típico de otros
países MICAT? Prueba A aplicada a la Tabla 6 de Chico et al. (2017).
Salida: results/f5/contexto_micat.csv y resumen."""
import sys, os, math
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
import pandas as pd
from iso9223 import r_acero, categoria, fuera_de_rango, CATS

AQUI = os.path.dirname(__file__)
t = pd.read_csv(os.path.join(AQUI, "..", "data", "micat_chico2017_tabla6.csv"))
t["est"] = [r_acero(r.T_C, r.HR_pct, r.SO2_mgm2d, r.Cl_mgm2d) for _, r in t.iterrows()]
t["ratio"] = t.est / t.acero_1a_um
t["cat_med"] = [categoria(v, "acero") for v in t.acero_1a_um]
t["cat_est"] = [categoria(v, "acero") for v in t.est]
t["dif_cat"] = [CATS.index(b) - CATS.index(a) for a, b in zip(t.cat_med, t.cat_est)]
t["fuera_rango"] = [",".join(fuera_de_rango(r.T_C, r.HR_pct, r.SO2_mgm2d, r.Cl_mgm2d)) or "-" for _, r in t.iterrows()]
os.makedirs(os.path.join(AQUI, "..", "results", "f5"), exist_ok=True)
t.to_csv(os.path.join(AQUI, "..", "results", "f5", "contexto_micat.csv"), index=False, float_format="%.4g")

ec = pd.read_csv(os.path.join(AQUI, "..", "results", "f3", "validacion_micat.csv"))
lr = np.log(t.ratio)
print(f"MICAT otros países: n = {len(t)} filas ({t.codigo.nunique()} estaciones)")
print(f"  razón FDR/medido: media geométrica {math.exp(lr.mean()):.3f}; "
      f"desviación típica de ln(razón) {lr.std(ddof=1):.3f}")
print(f"  aciertos de categoría: {(t.dif_cat == 0).sum()}/{len(t)} = {(t.dif_cat == 0).mean():.2f}; "
      f"FDR subestima categoría: {(t.dif_cat < 0).sum()}; sobreestima: {(t.dif_cat > 0).sum()}")
print(f"  medida dentro de la banda -33/+50 %: {((1/t.ratio >= 0.67) & (1/t.ratio <= 1.5)).sum()}/{len(t)}")
# por estación (media geométrica de sus años)
pe = t.groupby("codigo").ratio.apply(lambda s: math.exp(np.log(s).mean()))
print("Ecuador (prueba A, acero): percentil de cada razón dentro de las filas de otros países")
for _, r in ec.iterrows():
    p = (t.ratio < r.acero_A_ratio).mean() * 100
    print(f"  {r.estacion:14s} razón {r.acero_A_ratio:.2f} -> percentil {p:.0f}")
lr_ec = np.log(ec.acero_A_ratio)
print(f"Ecuador: media geométrica {math.exp(lr_ec.mean()):.3f}, sd ln {lr_ec.std(ddof=1):.3f}, "
      f"aciertos {int((ec.cat_acero_med == ec.cat_acero_A).sum())}/5")
# prueba de permutación simple: ¿la media de ln(razón) de Ecuador difiere de la de otros países?
rng = np.random.default_rng(20261209)
todo = np.r_[lr.values, lr_ec.values]
obs = lr_ec.mean() - lr.mean()
n = len(lr_ec)
cnt = 0
N = 20000
for _ in range(N):
    p = rng.permutation(todo)
    if abs(p[:n].mean() - p[n:].mean()) >= abs(obs):
        cnt += 1
print(f"Permutación (diferencia de medias de ln razón, Ecuador vs resto): p = {(cnt+1)/(N+1):.3f}")
print("Advertencia: filas del mismo sitio en años distintos no son independientes.")
