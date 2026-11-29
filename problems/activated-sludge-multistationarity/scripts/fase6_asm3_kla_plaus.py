"""Pendiente 1, caja plausible: ¿q(O) = demanda/(O_sat − O) puede decrecer si el lodo es realista?
Restricciones: parámetros ASM3 ×e^{±0,5}, TRS 3–30 d, S_S,in 20–400, X_S,in 20–600, TRH 2–24 h, y en cada punto usado
sólidos (X_S + X_H + X_STO + X_A) ≤ 8000 g DQO/m³. DE adversarial; objetivo = menor pendiente log-log de q.
Uso: python3 fase6_asm3_kla_plaus.py SEMILLA"""
import sys, json, numpy as np, warnings
warnings.filterwarnings('ignore')
from scipy.optimize import differential_evolution
from fase6_asm3_kla import P3, demand
from fase6_asm3_kla_q import KEYS
W = 0.5
bounds = [(np.log(P3[k]) - W, np.log(P3[k]) + W) for k in KEYS] + [(0.75, 0.9), (0.55, 0.7), (0.2, 0.27),
          (np.log(1 / 30), np.log(1 / 3)), (np.log(20), np.log(400)), (np.log(20), np.log(600)), (np.log(10), np.log(60)),
          (np.log(1 / 1.0), np.log(1 / (2 / 24)))]
def unpack(x):
    p = dict(P3)
    for i, k in enumerate(KEYS): p[k] = float(np.exp(x[i]))
    p['YSTO'], p['YH'], p['YA'] = x[13], x[14], x[15]
    return p, *[float(np.exp(v)) for v in x[16:]]
def curve(x, n=150):
    p, d, Sin, Xsin, Nin, D = unpack(x); Os = np.geomspace(0.005, 7.96, n); q = []
    for O in Os:
        v = demand(p, O, D, d, Sin, Xsin, Nin)
        ok = v is not None and v['Xs'] + v['XH'] + v['Xsto'] + v['XA'] <= 8000
        q.append(v['dem'] / (p['Osat'] - O) if ok else np.nan)
    return Os, np.array(q)
def obj(x):
    Os, q = curve(x); f = np.isfinite(q)
    if f.sum() < 8: return 1.0
    i = np.where(f)[0]; cont = np.diff(i) == 1          # sólo tramos contiguos
    s = np.diff(np.log(q[i])) / np.diff(np.log(Os[i]))
    return float(np.min(s[cont])) if cont.any() else 1.0
if __name__ == '__main__':
    seed = int(sys.argv[1])
    res = differential_evolution(obj, bounds, seed=seed, popsize=15, maxiter=150, polish=False, tol=1e-12)
    p, d, Sin, Xsin, Nin, D = unpack(res.x)
    print(f"[plausible {seed}] menor pendiente log-log de q = {res.fun:.5f} (< 0 rompería la unicidad de la coexistencia)")
    print(json.dumps({k: round(float(v), 5) for k, v in p.items()}), f"TRS={1/d:.1f} d TRH={24/D:.1f} h Sin={Sin:.1f} Xsin={Xsin:.1f} Nin={Nin:.1f}")
