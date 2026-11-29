"""Búsqueda adversarial para L2.1 con N exacto: F(0) > 0, así que la multiplicidad exige que F vuelva a
cruzar hacia arriba después del primer cruce. Objetivo a minimizar: −(máximo relativo de F después del primer
cruce). Si el óptimo es < 0 ... F volvió a ser positiva → ≥ 3 equilibrios. Uso: python3 ... semilla"""
import sys, json, numpy as np, warnings
warnings.filterwarnings('ignore')
from scipy.optimize import differential_evolution
from fase2_L21_Nexacto import F_curve, nroots, BSM1
keys = list(BSM1)
lb = [np.log(BSM1[k]) - 1.0 for k in keys] + [np.log(1 / 3), np.log(1 / 80), np.log(5), np.log(1), np.log(5), 0, 0]
ub = [np.log(BSM1[k]) + 1.0 for k in keys] + [np.log(1 / 0.05), np.log(1 / 2), np.log(800), np.log(800), np.log(100), 20, 40]
def unpack(x):
    p = {k: float(np.exp(x[i])) for i, k in enumerate(keys)}
    p['YH'] = min(p['YH'], 0.8); p['YA'] = min(p['YA'], 0.35); p['fP'] = min(p['fP'], 0.2)
    n = len(keys)
    op = dict(D=float(np.exp(x[n])), d=float(np.exp(x[n + 1])), Sin=float(np.exp(x[n + 2])), Xsin=float(np.exp(x[n + 3])),
              Nin=float(np.exp(x[n + 4])), SNDin=float(x[n + 5]), XNDin=float(x[n + 6]))
    return p, op
def score(x):
    p, op = unpack(x)
    out = F_curve(p, **op, n=400)
    if out is None: return 1.0
    r, F, _ = out
    f = np.where(np.isfinite(F))[0]
    if len(f) < 5: return 1.0
    Fv = F[f] / (np.max(np.abs(F[f])) + 1e-12)
    neg = np.where(Fv < 0)[0]
    if len(neg) == 0: return 1.0
    after = Fv[neg[0]:]
    return float(-np.max(after))   # < 0 si F vuelve a ser positiva
res = differential_evolution(score, list(zip(lb, ub)), seed=int(sys.argv[1]), popsize=25, maxiter=200, polish=False, tol=1e-12)
p, op = unpack(res.x); r, F, _ = F_curve(p, **op, n=50000)
print(f"[semilla {sys.argv[1]}] objetivo = {res.fun:.6f} (negativo = hay ≥3 equilibrios); raíces = {nroots(F)}")
print(json.dumps({k: round(v, 5) for k, v in p.items()}), json.dumps({k: round(v, 5) for k, v in op.items()}))
