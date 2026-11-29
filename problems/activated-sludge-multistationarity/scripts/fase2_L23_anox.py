"""Fase 2, L2.3: un solo tanque con kLa fijo, nitrificación y desnitrificación simultáneas (ASM1 reducido).

Estados: S, XH, NH (S_NH), NO (S_NO), XA, O. Sedimentador ideal. El interruptor anóxico
K_OH/(K_OH+O) DECRECE con O: la cinética deja de ser monótona y el argumento de L2.2 no aplica.

  muH  = muHm s(S) [ gO + etag (1-gO) gNO ]     s = S/(KS+S), gO = O/(KOH+O), gNO = NO/(KNO+NO)
  muA  = muAm NH/(KNH+NH) * O/(KOA+O)
  S'   = D(Sin-S) - muH XH / YH
  XH'  = (muH - bH - d) XH
  NH'  = D(Nin-NH) - iXB muH XH - (iXB + 1/YA) muA XA
  NO'  = -D NO + muA XA / YA - (1-YH)/(2.86 YH) * muHax XH          (muHax = parte anóxica de muH)
  XA'  = (muA - bA - d) XA
  O'   = kLa(Osat-O) - (1-YH)/YH * muHae XH - (4.57-YA)/YA * muA XA
Equilibrios con XH, XA > 0: se buscan todas las raíces con arranques múltiples y se clasifican por
los autovalores del jacobiano completo (6×6).
"""
import numpy as np
from scipy.optimize import fsolve

ASM1 = dict(muHm=6.0, KS=20.0, KOH=0.2, KNO=0.5, etag=0.8, bH=0.62, YH=0.67, muAm=0.8, KNH=1.0,
            KOA=0.4, bA=0.05, YA=0.24, iXB=0.086, Osat=8.0)


def rhs(y, p, D, d, kla, Sin, Nin):
    S, XH, NH, NO, XA, O = y
    s = S / (p['KS'] + S); gO = O / (p['KOH'] + O); gNO = NO / (p['KNO'] + NO)
    muae = p['muHm'] * s * gO
    muax = p['muHm'] * s * p['etag'] * (1 - gO) * gNO
    muA = p['muAm'] * NH / (p['KNH'] + NH) * O / (p['KOA'] + O)
    return np.array([
        D * (Sin - S) - (muae + muax) * XH / p['YH'],
        (muae + muax - p['bH'] - d) * XH,
        D * (Nin - NH) - p['iXB'] * (muae + muax) * XH - (p['iXB'] + 1 / p['YA']) * muA * XA,
        -D * NO + muA * XA / p['YA'] - (1 - p['YH']) / (2.86 * p['YH']) * muax * XH,
        (muA - p['bA'] - d) * XA,
        kla * (p['Osat'] - O) - (1 - p['YH']) / p['YH'] * muae * XH - (4.57 - p['YA']) / p['YA'] * muA * XA])


def jac(y, *a):
    f0 = rhs(y, *a); J = np.zeros((6, 6))
    for j in range(6):
        yy = y.copy(); h = 1e-7 * max(1, abs(yy[j])); yy[j] += h
        J[:, j] = (rhs(yy, *a) - f0) / h
    return J


def all_coexistence(p, D, d, kla, Sin, Nin, starts=60, rng=None):
    rng = rng or np.random.default_rng(0)
    sols = []
    # variables en escala log para mantener positividad
    def F(z):
        y = np.exp(z); f = rhs(y, p, D, d, kla, Sin, Nin)
        scale = np.array([D * Sin, max(y[1], 1) * D, D * Nin, D * Nin, max(y[4], 1) * D, kla * p['Osat']])
        return f / scale
    for _ in range(starts):
        z0 = np.log([rng.uniform(0.1, Sin), rng.uniform(10, 5000), rng.uniform(0.05, Nin),
                     rng.uniform(0.01, Nin), rng.uniform(1, 500), rng.uniform(0.005, p['Osat'])])
        z, info, ier, _ = fsolve(F, z0, full_output=True, xtol=1e-12)
        if ier != 1:
            continue
        y = np.exp(z)
        if np.max(np.abs(F(z))) > 1e-9 or y[1] < 1e-3 or y[4] < 1e-3:
            continue
        if not any(np.allclose(y, s, rtol=1e-5) for s in sols):
            sols.append(y)
    out = []
    for y in sols:
        ev = np.linalg.eigvals(jac(y, p, D, d, kla, Sin, Nin))
        out.append((y, max(ev.real) < 0))
    return out


if __name__ == '__main__':
    rng = np.random.default_rng(7)
    p = dict(ASM1)
    found = []
    N = 400
    for k in range(N):
        Sin, Nin = rng.uniform(100, 600), rng.uniform(20, 70)
        SRT, HRT = np.exp(rng.uniform(np.log(5), np.log(40))), np.exp(rng.uniform(np.log(0.15), np.log(1.5)))
        kla = np.exp(rng.uniform(np.log(5), np.log(200)))
        res = all_coexistence(p, 1 / HRT, 1 / SRT, kla, Sin, Nin, starts=40, rng=rng)
        if len(res) >= 2:
            found.append((Sin, Nin, SRT, HRT, kla, res))
            print(f"[{k}] S_in={Sin:.0f} N_in={Nin:.1f} TRS={SRT:.1f} TRH={HRT:.2f} kLa={kla:.1f}: "
                  + "; ".join(f"O={y[5]:.3f} NH={y[2]:.2f} NO={y[3]:.2f} XA={y[4]:.0f} {'E' if st else 'I'}" for y, st in res))
    print(f"\n{len(found)} de {N} casos con >= 2 equilibrios de coexistencia")
