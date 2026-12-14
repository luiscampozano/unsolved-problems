"""F3i — Robustez del hundimiento frente al filtro de saltos de fase (pre-registro v11).
Robusto = vertical < -3 mm/año con filtro Y sin filtro (y fiable en la versión con filtro).
Uso: python scripts/f3i_robustez.py   Salidas: results/f3i_zonas.csv, results/f3i_focos_robustos.csv, results/f3i_mapa_robusto.png, results/f3i_guec.json
"""
import json, pathlib, sys
import numpy as np, pandas as pd
from scipy import ndimage
R = pathlib.Path(__file__).resolve().parents[1]; OUT = R / "results"
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from f3f_vertical import ZONAS, caja
from f3g_absoluto_guec import sirgas

a = np.load(OUT / "f3f_vertical.npz"); b = np.load(OUT / "f3f_vertical_sinfiltro.npz"); t = a["transform"]
vf = np.where(a["fiable"], a["vu"], np.nan)
vs = np.where(b["fiable"], b["vu"], np.nan)
filas = []
for zona, bb in ZONAS.items():
    r, c = caja(t, *bb)
    mf, ms = np.nanmedian(vf[r, c]), np.nanmedian(vs[r, c])
    clase = ("hundimiento robusto" if (mf < -3 and ms < -3) else
             "estable (|v| < 3 en ambas)" if (abs(mf) < 3 and abs(ms) < 3) else "indeterminada (depende del método)")
    filas.append(dict(zona=zona, con_filtro=round(float(mf), 2), sin_filtro=round(float(ms), 2), clase=clase))
Z = pd.DataFrame(filas); Z.to_csv(OUT / "f3i_zonas.csv", index=False); print(Z.to_string(index=False))
rob = (vf < -3) & (vs < -3)
lab, n = ndimage.label(rob)
focos = []
for k in range(1, n + 1):
    m = lab == k
    if m.sum() >= 20:
        rr, cc = np.nonzero(m)
        focos.append(dict(lon=round(t[0] + t[1] * (cc.mean() + .5), 4), lat=round(t[3] + t[5] * (rr.mean() + .5), 4), pixeles=int(m.sum()),
                          area_km2=round(m.sum() * abs(t[1] * t[5]) * 111.2 ** 2, 2),
                          con_filtro=round(float(np.median(vf[m])), 1), sin_filtro=round(float(np.median(vs[m])), 1)))
F = pd.DataFrame(focos).sort_values("area_km2", ascending=False); F.to_csv(OUT / "f3i_focos_robustos.csv", index=False); print(F.to_string(index=False))
# validación GUEC en ambas versiones
pg, (vg, sg) = sirgas("GUEC")
c0, r0 = int((pg[0] - t[0]) / t[1]), int((pg[1] - t[3]) / t[5])
g = {}
for nom, v in (("con_filtro", vf), ("sin_filtro", vs)):
    w = v[r0 - 2:r0 + 3, c0 - 2:c0 + 3]; w = w[np.isfinite(w)]
    g[nom] = dict(pixeles=int(len(w)), radar=float(np.median(w)) if len(w) else None, gnss=vg, sigma=sg)
(OUT / "f3i_guec.json").write_text(json.dumps(g, indent=1)); print(json.dumps(g))
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
sh = vf.shape; ext = [t[0], t[0] + t[1] * sh[1], t[3] + t[5] * sh[0], t[3]]
fig, ax = plt.subplots(figsize=(8, 8))
base = np.where(np.isfinite(vf) & np.isfinite(vs), 0.0, np.nan)
ax.imshow(base, extent=ext, cmap="Greys", vmin=-1, vmax=3, alpha=0.4)
im = ax.imshow(np.where(rob, np.fmax(vf, vs), np.nan), extent=ext, cmap="Reds_r", vmin=-15, vmax=-3)
ax.plot(*pg, "k^"); ax.annotate("GUEC", pg, xytext=(4, 4), textcoords="offset points")
plt.colorbar(im, label="hundimiento robusto (mm/año; el menos negativo de las dos versiones)", shrink=0.75)
ax.set_title("Hundimiento robusto 2016–2026: < −3 mm/año con y sin filtro de saltos de fase\n(gris: píxeles con dato en ambas versiones)", fontsize=10)
fig.tight_layout(); fig.savefig(OUT / "f3i_mapa_robusto.png", dpi=140)
