"""L2.3 con la reducción por balance de electrones.

Sumando el balance de O y 2,86 × el de NO₃ desaparece la fracción aerobia φ:
   Ψ(O, NO) = κ(O_sat − O) − 2,86·NO − γ₃·R − c₄·(N_in − N(O))/q = 0
   c₄ = (1,71 − Y_A)/Y_A,  q = i_XB + 1/Y_A,  γ₃ = (1−Y_H)/Y_H − c₄ i_XB / q,  R = Y_H (S_in − S(O,NO)).
Con γ₃ ≥ 0, Ψ es estrictamente decreciente en O y en NO: para cada O hay a lo más un NO = h(O).
Queda una sola ecuación en O, el balance de NO₃ a lo largo de la curva:
   G(O) = A/Y_A − c₁ R (1 − φ) − h(O),   A = (N_in − N(O) − i_XB R)/q.
Este script: (1) verifica la identidad simbólica; (2) busca, con muestreo amplio y con evolución
diferencial adversarial, parámetros donde G tenga ≥ 2 raíces (dos coexistencias).
"""
import sys
import numpy as np
import sympy as sp

# ---------- (1) identidad simbólica ----------
kap, Osat, O, NO, R, A, phi, YH, YA, iXB, Nin, N = sp.symbols('kappa O_sat O NO R A phi Y_H Y_A i_XB N_in N', positive=True)
c1 = (1 - YH) / (sp.Rational(286, 100) * YH); c2 = (1 - YH) / YH; c3 = (sp.Rational(457, 100) - YA) / YA
q = iXB + 1 / YA; c4 = (sp.Rational(171, 100) - YA) / YA
Obal = kap * (Osat - O) - c2 * R * phi - c3 * A
NObal = A / YA - c1 * R * (1 - phi) - NO
Psi = Obal + sp.Rational(286, 100) * NObal
Asub = (Nin - N - iXB * R) / q
target = kap * (Osat - O) - sp.Rational(286, 100) * NO - (c2 - c4 * iXB / q) * R - c4 * (Nin - N) / q
assert sp.simplify(Psi.subs(A, Asub) - target) == 0
print("OK: Ψ = balance O + 2,86·balance NO₃ no depende de φ")

ASM1 = dict(muHm=6.0, KS=20.0, KOH=0.2, KNO=0.5, etag=0.8, bH=0.62, YH=0.67, muAm=0.8, KNH=1.0,
            KOA=0.4, bA=0.05, YA=0.24, iXB=0.086, Osat=8.0)


def G_curve(p, d, kappa, Sin, Nin_, nO=400):
    """Devuelve (O, G(O)) en la malla, NaN donde no hay coexistencia factible."""
    mH, mA = p['bH'] + d, p['bA'] + d
    Os = np.geomspace(1e-4, p['Osat'] * 0.999, nO)
    gO = Os / (p['KOH'] + Os); iO = 1 - gO
    gA = p['muAm'] * Os / (p['KOA'] + Os)
    okA = gA > mA
    N_ = np.where(okA, p['KNH'] * mA / np.maximum(gA - mA, 1e-300), np.inf)
    YHv, YAv, ix = p['YH'], p['YA'], p['iXB']
    qv = ix + 1 / YAv; c4v = (1.71 - YAv) / YAv; c1v = (1 - YHv) / (2.86 * YHv)
    g3 = (1 - YHv) / YHv - c4v * ix / qv

    def SofNO(NOv):
        T = gO + p['etag'] * iO * NOv / (p['KNO'] + NOv)
        ok = p['muHm'] * T > mH
        S = np.where(ok, p['KS'] * mH / np.maximum(p['muHm'] * T - mH, 1e-300), np.inf)
        return S, T

    def psi(NOv):
        S, _ = SofNO(NOv)
        Rv = np.where(np.isfinite(S), YHv * (Sin - S), -np.inf)
        return kappa * (p['Osat'] - Os) - 2.86 * NOv - g3 * Rv - c4v * (Nin_ - N_) / qv
    # bisección vectorizada en NO ∈ [0, NOmax]: Ψ decreciente en NO (si γ₃ ≥ 0)
    lo = np.zeros_like(Os); hi = np.full_like(Os, kappa * p['Osat'] / 2.86 + Nin_)
    plo = psi(lo)
    for _ in range(70):
        mid = 0.5 * (lo + hi); pm = psi(mid)
        pos = pm > 0
        lo = np.where(pos, mid, lo); hi = np.where(pos, hi, mid)
    NOv = 0.5 * (lo + hi)
    S, T = SofNO(NOv)
    Rv = YHv * (Sin - S)
    Av = (Nin_ - N_ - ix * Rv) / qv
    feas = okA & np.isfinite(S) & (S < Sin) & (Av > 0) & (plo > 0) & (np.abs(psi(NOv)) < 1e-6 * (1 + kappa * p['Osat']))
    phi = gO / T
    G = Av / YAv - c1v * Rv * (1 - phi) - NOv
    return Os, np.where(feas, G, np.nan), g3


def n_roots(Os, G):
    c = 0
    for i in range(len(G) - 1):
        if np.isfinite(G[i]) and np.isfinite(G[i + 1]) and np.sign(G[i]) != np.sign(G[i + 1]):
            c += 1
    return c


def sample(rng, wide=1.5):
    p = dict(ASM1)
    for key in ('muHm', 'KS', 'KOH', 'KNO', 'bH', 'muAm', 'KNH', 'KOA', 'bA'):
        p[key] = ASM1[key] * np.exp(rng.uniform(-wide, wide))
    p['etag'] = rng.uniform(0.2, 1.0)
    p['YH'] = rng.uniform(0.45, 0.8); p['YA'] = rng.uniform(0.1, 0.35); p['iXB'] = rng.uniform(0.04, 0.1)
    op = dict(Sin=np.exp(rng.uniform(np.log(30), np.log(1500))), Nin=np.exp(rng.uniform(np.log(5), np.log(300))),
              SRT=np.exp(rng.uniform(np.log(2), np.log(80))), HRT=np.exp(rng.uniform(np.log(0.05), np.log(3))),
              kla=np.exp(rng.uniform(np.log(1), np.log(500))))
    return p, op


if __name__ == '__main__':
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    hist, hits = {}, []
    for k in range(N):
        p, op = sample(rng)
        Os, G, g3 = G_curve(p, 1 / op['SRT'], op['kla'] * op['HRT'], op['Sin'], op['Nin'])
        if g3 < 0:
            continue
        r = n_roots(Os, G)
        hist[r] = hist.get(r, 0) + 1
        if r >= 2:
            hits.append((p, op, r))
    print("histograma de número de raíces:", dict(sorted(hist.items())))
    for p, op, r in hits[:5]:
        print(r, {k: round(v, 4) for k, v in p.items()}, {k: round(v, 3) for k, v in op.items()})
