"""Fase 2, L2.4 (conjetura): kLa fijo + muerte–regeneración + hidrólisis + nitrificantes + N
(amonificación instantánea): ¿a lo más una coexistencia?

Reducción exacta (usa L2.1): para cada O, el crecimiento fija S(O) y N(O) (ambos decrecientes en O).
Con S y N fijos, L2.1 da un único (X_BH, X_S, X_BA):
   c = D (S_in − S),  r = X_S/X_BH resuelve  c (A' + den·d·r) = K (mH/YH − kh r/(KX + r))
   X_BH = c / (mH/YH − kh r/(KX + r)),   X_BA = (D (N_in − N) − δ X_BH) / den
Balance de O:  Phi(O) = kLa (O_sat − O) − (1−YH)/YH·mH·X_BH − (4,57−YA)/YA·mA·X_BA = 0.
La demanda no tiene por qué ser monótona; aquí se cuenta cuántas raíces tiene Phi con parámetros muestreados.
"""
import numpy as np
from scipy.optimize import brentq

BASE = dict(muH=4.0, KS=10.0, KOH=0.2, bH=0.3, kh=3.0, KX=0.1, muA=0.5, KNH=1.0, KOA=0.4, bA=0.05,
            YH=0.67, YA=0.24, fP=0.08, iXB=0.08, iXP=0.06, Osat=8.0)


def solve_given_O(p, O, D, d, Sin, Xsin, Nin):
    mH, mA = p['bH'] + d, p['bA'] + d
    gH = p['muH'] * O / (p['KOH'] + O); gA = p['muA'] * O / (p['KOA'] + O)
    if gH <= mH or gA <= mA:
        return None
    S = p['KS'] * mH / (gH - mH); N = p['KNH'] * mA / (gA - mA)
    if S >= Sin:
        return None
    e = p['iXB'] - p['fP'] * p['iXP']
    den = (p['iXB'] + 1 / p['YA']) * mA - e * p['bA']
    dl = p['iXB'] * mH - e * p['bH']
    Ap = den * (mH / p['YH'] - (1 - p['fP']) * p['bH']) + (1 - p['fP']) * p['bA'] * dl
    c = D * (Sin - S)
    K = den * (c + D * Xsin) + (1 - p['fP']) * p['bA'] * D * (Nin - N)
    g = lambda r: r / (p['KX'] + r)
    f = lambda r: c * (Ap + den * d * r) - K * (mH / p['YH'] - p['kh'] * g(r))
    # f crece estrictamente en r; raíz única si cambia de signo con mH/YH - kh g(r) > 0
    rmax = np.inf if p['kh'] <= mH / p['YH'] else p['KX'] * (mH / p['YH']) / (p['kh'] - mH / p['YH'])
    hi = min(rmax * (1 - 1e-12), 1e9)
    if f(0) > 0 or f(hi) < 0:
        return None
    r = brentq(f, 0, hi, xtol=1e-14, rtol=1e-14)
    XH = c / (mH / p['YH'] - p['kh'] * g(r))
    XA = (D * (Nin - N) - dl * XH) / den
    if XA <= 0:
        return None
    return XH, XA, S, N, r


def phi_roots(p, D, d, kla, Sin, Xsin, Nin, n=1500):
    Os = np.geomspace(1e-3, p['Osat'] * 0.999, n)
    vals = []
    for O in Os:
        sol = solve_given_O(p, O, D, d, Sin, Xsin, Nin)
        if sol is None:
            vals.append(np.nan); continue
        XH, XA = sol[0], sol[1]
        mH, mA = p['bH'] + d, p['bA'] + d
        vals.append(kla * (p['Osat'] - O) - (1 - p['YH']) / p['YH'] * mH * XH - (4.57 - p['YA']) / p['YA'] * mA * XA)
    v = np.array(vals)
    roots = [Os[i] for i in range(n - 1) if np.isfinite(v[i]) and np.isfinite(v[i + 1]) and np.sign(v[i]) != np.sign(v[i + 1])]
    # monotonía de la demanda en el tramo factible
    dv = np.diff(v)
    nonmono = np.nansum(dv > 0)
    return roots, int(nonmono)


if __name__ == '__main__':
    rng = np.random.default_rng(11)
    multi, nonmono_cases, withroot = [], 0, 0
    N = 1500
    for k in range(N):
        p = {key: val * (np.exp(rng.uniform(-0.4, 0.4)) if key not in ('Osat',) else 1) for key, val in BASE.items()}
        p['YH'] = min(p['YH'], 0.85); p['YA'] = min(p['YA'], 0.4); p['fP'] = min(p['fP'], 0.2)
        Sin, Xsin, Nin = rng.uniform(20, 300), rng.uniform(50, 500), rng.uniform(15, 80)
        SRT, HRT = np.exp(rng.uniform(np.log(3), np.log(40))), np.exp(rng.uniform(np.log(0.1), np.log(1.5)))
        kla = np.exp(rng.uniform(np.log(10), np.log(500)))
        roots, nm = phi_roots(p, 1 / HRT, 1 / SRT, kla, Sin, Xsin, Nin, n=600)
        withroot += bool(roots)
        nonmono_cases += nm > 0
        if len(roots) >= 2:
            multi.append((k, len(roots), round(SRT, 1), round(HRT, 2), round(kla), [round(x, 3) for x in roots]))
    print(f"{N} casos (parámetros cinéticos ×e^±0,4 alrededor de BSM1): {withroot} con coexistencia, "
          f"{len(multi)} con >= 2 coexistencias, {nonmono_cases} con Phi no monótona en algún tramo")
    for m in multi[:10]:
        print("  ", m)
