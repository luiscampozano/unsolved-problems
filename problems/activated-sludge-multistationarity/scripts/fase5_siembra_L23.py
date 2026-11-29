"""Siembra + desnitrificación simultánea (L2.3 con X_H,in > 0): ¿puede haber varias coexistencias?

Modelo de fase2_L23_anox.py con D·X_H,in en la ecuación de X_H. Reducción:
  balance de S:  μ X_H / D = Y_H (S_in − S) =: R      (igual que sin siembra)
  X_H:           D X_H,in + (μ − m_H) X_H = 0  ⇒  X_H(S) = (Y_H D (S_in − S) + D X_H,in)/m_H
  crecimiento:   μ_H,máx s(S) T(O,NO) = m_H − D X_H,in / X_H(S)   (raíz única de S en (0, S_in))
  Ψ y G:         las mismas de fase2_L23_psi.py (Ψ no cambia porque usa R).
Muestreo + evolución diferencial en una caja realista (b_H endógeno ≤ 0,6) y en una amplia; X_H,in ∈ [0,5; 60].
Uso: python3 fase5_siembra_L23.py [validar | caja SEMILLA | amplia SEMILLA | muestreo SEMILLA N]
"""
import sys, json, numpy as np, warnings
warnings.filterwarnings('ignore')
from fase2_L23_psi import ASM1
from fase2_L23_caja import BOX, OPS


def S_of(p, d, D, Sin, XHin, T):
    """Raíz en S de μ_H,máx s(S) T − m_H + D X_H,in / X_H(S) = 0 (vectorizado en T)."""
    mH = p['bH'] + d
    lo = np.zeros_like(T); hi = np.full_like(T, Sin)
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        XH = (p['YH'] * D * (Sin - mid) + D * XHin) / mH
        f = p['muHm'] * mid / (p['KS'] + mid) * T - mH + D * XHin / XH
        neg = f < 0
        lo = np.where(neg, mid, lo); hi = np.where(neg, hi, mid)
    return 0.5 * (lo + hi)


def G_curve_seed(p, d, D, kappa, Sin, Nin_, XHin, nO=300):
    mA = p['bA'] + d
    Os = np.geomspace(1e-4, p['Osat'] * 0.999, nO)
    gO = Os / (p['KOH'] + Os); iO = 1 - gO
    gA = p['muAm'] * Os / (p['KOA'] + Os)
    okA = gA > mA
    N_ = np.where(okA, p['KNH'] * mA / np.maximum(gA - mA, 1e-300), np.inf)
    YHv, YAv, ix = p['YH'], p['YA'], p['iXB']
    qv = ix + 1 / YAv; c4v = (1.71 - YAv) / YAv; c1v = (1 - YHv) / (2.86 * YHv)
    g3 = (1 - YHv) / YHv - c4v * ix / qv

    def psi(NOv):
        T = gO + p['etag'] * iO * NOv / (p['KNO'] + NOv)
        S = S_of(p, d, D, Sin, XHin, T)
        return kappa * (p['Osat'] - Os) - 2.86 * NOv - g3 * YHv * (Sin - S) - c4v * (Nin_ - N_) / qv, S, T
    lo = np.zeros_like(Os); hi = np.full_like(Os, kappa * p['Osat'] / 2.86 + Nin_)
    plo = psi(lo)[0]
    for _ in range(70):
        mid = 0.5 * (lo + hi); pm = psi(mid)[0]
        pos = pm > 0
        lo = np.where(pos, mid, lo); hi = np.where(pos, hi, mid)
    NOv = 0.5 * (lo + hi)
    pv, S, T = psi(NOv)
    R = YHv * (Sin - S)
    A = (Nin_ - N_ - ix * R) / qv
    feas = okA & (A > 0) & (plo > 0) & (g3 >= 0)
    phi = gO / T
    G = A / YAv - c1v * R * (1 - phi) - NOv
    return Os, np.where(feas, G, np.nan), dict(S=S, NO=NOv, R=R, A=A, N=N_)


def nroots(G):
    return sum(1 for i in range(len(G) - 1) if np.isfinite(G[i]) and np.isfinite(G[i + 1]) and np.sign(G[i]) != np.sign(G[i + 1]))


def back_score(G):
    """< 0 si G vuelve a cruzar cero tras el primer cruce (≥ 2 coexistencias)."""
    f = np.isfinite(G)
    if f.sum() < 8: return 1.0
    g = G[f] / (np.max(np.abs(G[f])) + 1e-12); sg = np.sign(g)
    cr = np.where(sg[1:] != sg[:-1])[0]
    if len(cr) == 0: return -1.0 + 0.5 * (1 - np.min(np.abs(g))) + 1.0
    return float(-np.max(sg[0] * g[cr[0] + 1:]))


def validate():
    from scipy.integrate import solve_ivp
    from fase2_L23_anox import rhs as rhs0
    p = dict(ASM1); Sin, Nin, SRT, HRT, kla, XHin = 200.0, 30.0, 10.0, 0.3, 60.0, 20.0
    D, d = 1 / HRT, 1 / SRT
    def rhs(t, y):
        f = rhs0(np.maximum(y, 0), p, D, d, kla, Sin, Nin); f[1] += D * XHin; return f
    s = solve_ivp(rhs, (0, 3000), [Sin / 2, 1000, Nin / 2, 5, 100, 1], method='LSODA', rtol=1e-10, atol=1e-10)
    y = s.y[:, -1]
    Os, G, aux = G_curve_seed(p, d, D, kla * HRT, Sin, Nin, XHin, nO=20000)
    i = [k for k in range(len(G) - 1) if np.isfinite(G[k]) and np.isfinite(G[k + 1]) and np.sign(G[k]) != np.sign(G[k + 1])]
    print(f"validación: simulación O={y[5]:.4f} NO={y[3]:.3f} S={y[0]:.3f} | reducción O={[round(Os[k], 4) for k in i]} "
          f"NO={[round(aux['NO'][k], 3) for k in i]} S={[round(aux['S'][k], 3) for k in i]}")


WIDE = {k: ((ASM1[k] * np.exp(-1.5)), (ASM1[k] * np.exp(1.5))) if k not in ('etag', 'YH', 'YA', 'iXB') else
        {'etag': (0.2, 1.0), 'YH': (0.45, 0.8), 'YA': (0.1, 0.35), 'iXB': (0.04, 0.1)}[k] for k in BOX}
OPW = dict(Sin=(30, 1500), Nin=(5, 300), SRT=(2, 80), HRT=(0.05, 3), kla=(1, 500), XHin=(0.5, 60))
OPR = dict(OPS, XHin=(0.5, 60))


def run_de(mode, seed):
    from scipy.optimize import differential_evolution
    box = BOX if mode == 'caja' else WIDE; ops = OPR if mode == 'caja' else OPW
    bounds = list(box.values()) + [(np.log(a), np.log(b)) for a, b in ops.values()]
    def unpack(x):
        p = dict(ASM1); p.update({k: x[i] for i, k in enumerate(box)})
        op = {k: float(np.exp(x[len(box) + j])) for j, k in enumerate(ops)}
        return p, op
    def score(x):
        p, op = unpack(x)
        Os, G, _ = G_curve_seed(p, 1 / op['SRT'], 1 / op['HRT'], op['kla'] * op['HRT'], op['Sin'], op['Nin'], op['XHin'], nO=200)
        return back_score(G)
    res = differential_evolution(score, bounds, seed=seed, popsize=20, maxiter=150, tol=1e-12, polish=False)
    p, op = unpack(res.x)
    Os, G, _ = G_curve_seed(p, 1 / op['SRT'], 1 / op['HRT'], op['kla'] * op['HRT'], op['Sin'], op['Nin'], op['XHin'], nO=5000)
    print(f"[{mode} {seed}] objetivo = {res.fun:.5f} (< 0: ≥ 2 coexistencias con siembra); raíces = {nroots(G)}")
    print(json.dumps({k: round(float(v), 5) for k, v in p.items()}), json.dumps({k: round(v, 4) for k, v in op.items()}))


if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'validar'
    if mode == 'validar':
        validate()
    elif mode in ('caja', 'amplia'):
        run_de(mode, int(sys.argv[2]))
    elif mode == 'muestreo':
        rng = np.random.default_rng(int(sys.argv[2])); N = int(sys.argv[3]); hist = {}
        for k in range(N):
            p = dict(ASM1); p.update({kk: rng.uniform(a, b) for kk, (a, b) in WIDE.items()})
            op = {kk: float(np.exp(rng.uniform(np.log(a), np.log(b)))) for kk, (a, b) in OPW.items()}
            Os, G, _ = G_curve_seed(p, 1 / op['SRT'], 1 / op['HRT'], op['kla'] * op['HRT'], op['Sin'], op['Nin'], op['XHin'], nO=250)
            r = nroots(G); hist[r] = hist.get(r, 0) + 1
            if r >= 2: print("HIT", json.dumps({kk: round(float(v), 5) for kk, v in p.items()}), json.dumps({kk: round(v, 4) for kk, v in op.items()}))
        print("histograma:", dict(sorted(hist.items())))
