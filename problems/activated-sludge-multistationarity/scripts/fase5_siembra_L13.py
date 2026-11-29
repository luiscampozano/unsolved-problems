"""Conjetura de siembra, caso L1.3 (ASM1 heterótrofos + muerte–regeneración + hidrólisis, OD fijo) con
heterótrofos en el afluente (X_H,in > 0). Reducción exacta a una variable S ∈ (0, S*):
  X(S) = D X_H,in / (m − μ(S))                      (ecuación de X_H con siembra)
  c'(S) = D(S_in − S) + D X_H,in / Y                (la ecuación de S, usando μX = mX − D X_H,in)
  H = (m X − c' Y)/Y  →  g(r) = H/(k_h X) ∈ [0, 1)  →  r(S)
  R(S) = A X + d r X − c'(S) − D X_S,in = 0        (recta; A = m/Y − (1−f_P) b)
Cuenta raíces de R con muestreo amplio y búsqueda adversarial; registra si c' < 0 en alguna raíz."""
import sys, numpy as np, warnings
warnings.filterwarnings('ignore')
from scipy.optimize import differential_evolution
BASE = dict(muH=6.0, KS=20.0, b=0.62, Y=0.67, fP=0.08, kh=3.0, KX=0.03)
def R_curve(p, D, d, Sin, Xsin, XHin, n=4000):
    m = p['b'] + d
    if p['muH'] <= m: Smax = 1e6
    else: Smax = p['KS'] * m / (p['muH'] - m)
    # malla densa cerca de 0 y de S* (allí X → ∞)
    t = np.linspace(0, 1, n)
    S = Smax * (1 - np.geomspace(1, 1e-12, n)) * 0.5 + Smax * np.geomspace(1e-9, 1, n) * 0.5
    S = np.unique(np.concatenate([Smax * np.geomspace(1e-9, 0.5, n // 2), Smax * (1 - np.geomspace(0.5, 1e-13, n // 2))]))
    mu = p['muH'] * S / (p['KS'] + S)
    X = D * XHin / (m - mu)
    cp = D * (Sin - S) + D * XHin / p['Y']
    H = (m * X - cp * p['Y']) / p['Y']
    g = H / (p['kh'] * X)
    ok = (g >= 0) & (g < 1)
    r = np.where(ok, p['KX'] * g / np.maximum(1 - g, 1e-300), np.nan)
    A = m / p['Y'] - (1 - p['fP']) * p['b']
    R = A * X + d * r * X - cp - D * Xsin
    return S, np.where(ok, R, np.nan), cp
def roots(S, R, cp):
    idx = [i for i in range(len(R) - 1) if np.isfinite(R[i]) and np.isfinite(R[i + 1]) and np.sign(R[i]) != np.sign(R[i + 1])]
    return len(idx), any(cp[i] < 0 for i in idx)
if __name__ == '__main__':
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    hist, negc = {}, 0
    for k in range(40000):
        p = {kk: v * np.exp(rng.uniform(-1.5, 1.5)) for kk, v in BASE.items()}
        p['Y'] = min(p['Y'], 0.9); p['fP'] = min(p['fP'], 0.3)
        D = 1 / np.exp(rng.uniform(np.log(0.03), np.log(3))); d = 1 / np.exp(rng.uniform(np.log(1), np.log(80)))
        Sin, Xsin, XHin = np.exp(rng.uniform(np.log(0.01), np.log(800))), np.exp(rng.uniform(np.log(0.01), np.log(2000))), np.exp(rng.uniform(np.log(1e-4), np.log(200)))
        S, R, cp = R_curve(p, D, d, Sin, Xsin, XHin, n=800)
        nr, neg = roots(S, R, cp); hist[nr] = hist.get(nr, 0) + 1; negc += neg
    print("muestreo: histograma de número de equilibrios:", dict(sorted(hist.items())), " raíces con c'<0:", negc)
    # búsqueda adversarial: ¿R puede volver a cruzar?
    keys = list(BASE)
    lb = [np.log(BASE[k]) - 1.5 for k in keys] + [np.log(1/3), np.log(1/80), np.log(0.01), np.log(0.01), np.log(1e-4)]
    ub = [np.log(BASE[k]) + 1.5 for k in keys] + [np.log(1/0.03), 0.0, np.log(800), np.log(2000), np.log(200)]
    def unpack(x):
        p = {k: float(np.exp(x[i])) for i, k in enumerate(keys)}; p['Y'] = min(p['Y'], 0.9); p['fP'] = min(p['fP'], 0.3)
        return p, *[float(np.exp(v)) for v in x[len(keys):]]
    def score(x):
        p, D, d, Sin, Xsin, XHin = unpack(x)
        S, R, cp = R_curve(p, D, d, Sin, Xsin, XHin, n=300)
        f = np.isfinite(R)
        if f.sum() < 5: return 1.0
        Rv = R[f] / (np.max(np.abs(R[f])) + 1e-12); sg = np.sign(Rv); cr = np.where(sg[1:] != sg[:-1])[0]
        if len(cr) == 0: return 1.0
        return float(-np.max(sg[0] * Rv[cr[0] + 1:]))
    res = differential_evolution(score, list(zip(lb, ub)), seed=1, popsize=20, maxiter=150, polish=False, tol=1e-12)
    p, D, d, Sin, Xsin, XHin = unpack(res.x)
    S, R, cp = R_curve(p, D, d, Sin, Xsin, XHin, n=100000)
    print(f"adversarial: objetivo {res.fun:.5f} (negativo = ≥ 2 equilibrios); equilibrios = {roots(S, R, cp)}")
