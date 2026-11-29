"""Conjetura de siembra (L1.3 con X_H,in > 0): verificación por simulación del caso multiestable con mayor X_H,in
del muestreo, y umbral de siembra (X_H,in a partir del cual queda un solo estado)."""
import numpy as np, warnings
warnings.filterwarnings('ignore')
from scipy.integrate import solve_ivp
from fase5_siembra_L13 import R_curve, roots, BASE
rng = np.random.default_rng(0); best = None
for k in range(40000):
    p = {kk: v * np.exp(rng.uniform(-1.5, 1.5)) for kk, v in BASE.items()}
    p['Y'] = min(p['Y'], 0.9); p['fP'] = min(p['fP'], 0.3)
    D = 1 / np.exp(rng.uniform(np.log(0.03), np.log(3))); d = 1 / np.exp(rng.uniform(np.log(1), np.log(80)))
    Sin, Xsin, XHin = np.exp(rng.uniform(np.log(0.01), np.log(800))), np.exp(rng.uniform(np.log(0.01), np.log(2000))), np.exp(rng.uniform(np.log(1e-4), np.log(200)))
    S, R, cp = R_curve(p, D, d, Sin, Xsin, XHin, n=1600)
    if roots(S, R, cp)[0] >= 2 and (best is None or XHin > best[5]): best = (p, D, d, Sin, Xsin, XHin)
p, D, d, Sin, Xsin, XHin0 = best
m = p['b'] + d
print("caso:", {k: round(v, 4) for k, v in p.items()}, f"TRH={1/D:.4f} d TRS={1/d:.2f} d S_in={Sin:.3f} X_S,in={Xsin:.2f} X_H,in={XHin0:.3f}; S*={p['KS']*m/(p['muH']-m):.3f}")
def finals(XHin):
    def rhs(t, y):
        s_, xs, x = np.maximum(y, 0)
        mu = p['muH'] * s_ / (p['KS'] + s_); H = p['kh'] * xs * x / (p['KX'] * x + xs) if x + xs > 0 else 0
        return [D * (Sin - s_) - mu * x / p['Y'] + H, D * Xsin - d * xs + (1 - p['fP']) * p['b'] * x - H, D * XHin + (mu - m) * x]
    out = []
    for y0 in ([Sin, Xsin, XHin + 1e-9], [Sin, Xsin, 5000.0], [0.0, 10.0, 1.0], [Sin, 0.0, 50.0]):
        s = solve_ivp(rhs, (0, 30000), y0, method='LSODA', rtol=1e-11, atol=1e-13); out.append(s.y[:, -1])
    dist = []
    for z in out:
        if not any(np.allclose(z, w, rtol=1e-4, atol=1e-6) for w in dist): dist.append(z)
    return dist
for f in (1, 2, 5, 10, 30, 100):
    dist = finals(XHin0 * f)
    print(f"X_H,in = {XHin0*f:8.3f} mg/L: {len(dist)} estado(s) final(es): " + " | ".join(f"S={z[0]:.3f} X={z[2]:.3f}" for z in dist))
