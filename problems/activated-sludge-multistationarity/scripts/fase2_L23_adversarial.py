"""L2.3: búsqueda adversarial (evolución diferencial) de no-monotonía de G(O) dentro de una caja.
Objetivo a minimizar: la menor pendiente relativa de G en el tramo factible (G suele ser creciente).
Si el mínimo baja de 0, G deja de ser monótona y puede haber dos coexistencias.
Uso: python3 fase2_L23_adversarial.py caja|amplia semilla"""
import sys, json, numpy as np, warnings
warnings.filterwarnings('ignore')
from scipy.optimize import differential_evolution
from fase2_L23_psi import G_curve, n_roots, ASM1
from fase2_L23_caja import BOX, OPS
mode, seed = sys.argv[1], int(sys.argv[2])
keys = list(BOX) + list(OPS)
if mode == 'caja':
    bounds = [BOX[k] for k in BOX] + [(np.log(a), np.log(b)) for a, b in OPS.values()]
else:  # amplia: todos los cinéticos ×e^±1,5
    bounds = [((ASM1[k] * np.exp(-1.5)), (ASM1[k] * np.exp(1.5))) if k not in ('etag', 'YH', 'YA', 'iXB') else
              {'etag': (0.2, 1.0), 'YH': (0.45, 0.8), 'YA': (0.1, 0.35), 'iXB': (0.04, 0.1)}[k] for k in BOX] + \
             [(np.log(a), np.log(b)) for a, b in dict(Sin=(30, 1500), Nin=(5, 300), SRT=(2, 80), HRT=(0.05, 3), kla=(1, 500)).values()]
def unpack(x):
    p = dict(ASM1); p.update({k: x[i] for i, k in enumerate(BOX)})
    op = {k: float(np.exp(x[len(BOX) + j])) for j, k in enumerate(OPS)}
    return p, op
def score(x):
    p, op = unpack(x)
    Os, G, g3 = G_curve(p, 1 / op['SRT'], op['kla'] * op['HRT'], op['Sin'], op['Nin'], nO=200)
    if g3 < 0: return 1.0
    f = np.isfinite(G)
    if f.sum() < 8: return 1.0
    g = G[f]; o = np.log(Os[f])
    slope = np.diff(g) / np.diff(o) / (np.max(np.abs(g)) + 1e-9)
    return float(np.min(slope))
res = differential_evolution(score, bounds, seed=seed, popsize=25, maxiter=250, tol=1e-12, polish=False, workers=1)
p, op = unpack(res.x)
Os, G, _ = G_curve(p, 1 / op['SRT'], op['kla'] * op['HRT'], op['Sin'], op['Nin'], nO=5000)
print(f"[{mode} {seed}] mínima pendiente relativa = {res.fun:.5f}  raíces = {n_roots(Os, G)}")
print(json.dumps({k: round(float(v), 5) for k, v in p.items()}), json.dumps({k: round(v, 4) for k, v in op.items()}))
