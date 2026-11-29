"""Pendiente 1: ASM3 aerobio con kLa fijo (O como estado), heterótrofos con almacenamiento + nitrificantes + N.

Para cada O (τ = O/(K_O2+O), τ_A = O/(K_A,O2+O)), el núcleo heterótrofo queda en forma cerrada:
  g_ρ = (b_H τ + d)/(μ_H τ)  → ρ = X_STO/X_H = K_STO g_ρ/(1 − g_ρ)
  κ   = [(b_H τ + d)/Y_H + (b_STO τ + d) ρ]/Y_STO        (consumo de S_S por almacenamiento, por X_H)
  s(S) = κ/(k_STO τ)  → S
  recta κ X_H + d X_S = D(S_in − S + X_S,in),  hidrólisis  k_H r/(K_X + r) X_H = κ X_H − D(S_in − S)  → r, X_H
Nitrificantes: μ_A τ_A n(N) = b_A τ_A + d → N(O). N: D(N_in − N) = i_NBM (b_Hτ + d) X_H + (i_NBM + 1/Y_A)(b_A τ_A + d) X_A
                                                       − (i_NBM − f_XI i_NXI)(b_H τ X_H + b_A τ_A X_A)
Demanda de O: X_H [κ − d(1 + ρ) − f_XI b_H τ] + X_A [(4,57 − Y_A)/Y_A (b_A τ_A + d) + (1 − f_XI) b_A τ_A]
Pregunta: ¿la demanda es creciente en O? (si sí, el equilibrio con kLa fijo es único).
Uso: python3 fase6_asm3_kla.py [semilla N]
"""
import sys, numpy as np, warnings
warnings.filterwarnings('ignore')
from scipy.optimize import brentq

P3 = dict(kH=3.0, KX=1.0, kSTO=5.0, KO2=0.2, KS=2.0, KSTO=1.0, muH=2.0, bH=0.2, bSTO=0.2,
          muA=1.0, KANH4=1.0, KAO2=0.5, bA=0.15, YSTO=0.85, YH=0.63, YA=0.24, fXI=0.2, iNBM=0.07, iNXI=0.02, Osat=8.0)


def core(p, O, D, d, Sin, Xsin):
    tau = O / (p['KO2'] + O)
    grho = (p['bH'] * tau + d) / (p['muH'] * tau)
    if grho >= 1: return None
    rho = p['KSTO'] * grho / (1 - grho)
    kap = ((p['bH'] * tau + d) / p['YH'] + (p['bSTO'] * tau + d) * rho) / p['YSTO']
    s = kap / (p['kSTO'] * tau)
    if s >= 1: return None
    S = p['KS'] * s / (1 - s)
    if S >= Sin: return None
    c, K = D * (Sin - S), D * (Sin - S + Xsin)
    # kH g(r) = κ − c(κ + d r)/K  (Φ creciente en r)
    Phi = lambda r: p['kH'] * r / (p['KX'] + r) - kap + c * (kap + d * r) / K
    if Phi(0) > 0: return None
    hi = 1.0
    while Phi(hi) < 0 and hi < 1e12: hi *= 10
    if Phi(hi) < 0: return None
    r = brentq(Phi, 0, hi, xtol=1e-14, rtol=1e-14)
    XH = K / (kap + d * r)
    return dict(tau=tau, rho=rho, kap=kap, S=S, r=r, XH=XH, Xs=r * XH, Xsto=rho * XH)


def demand(p, O, D, d, Sin, Xsin, Nin):
    c = core(p, O, D, d, Sin, Xsin)
    if c is None: return None
    tA = O / (p['KAO2'] + O); mA = p['bA'] * tA + d
    if p['muA'] * tA <= mA: return None
    N = p['KANH4'] * mA / (p['muA'] * tA - mA)
    e = p['iNBM'] - p['fXI'] * p['iNXI']
    tau = c['tau']; XH = c['XH']
    num = D * (Nin - N) - p['iNBM'] * (p['bH'] * tau + d) * XH + e * p['bH'] * tau * XH
    den = (p['iNBM'] + 1 / p['YA']) * mA - e * p['bA'] * tA
    XA = num / den
    if XA <= 0: return None
    dH = XH * (c['kap'] - d * (1 + c['rho']) - p['fXI'] * p['bH'] * tau)
    dA = XA * ((4.57 - p['YA']) / p['YA'] * mA + (1 - p['fXI']) * p['bA'] * tA)
    return dict(c, N=N, XA=XA, dem=dH + dA, dH=dH, dA=dA)


if __name__ == '__main__':
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    Ncases = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    stats = dict(casos=0, dem_mono=0, dem_no=0, XH_mono=0, XH_no=0, kap_mono=0, kap_no=0)
    worst = 0
    for k in range(Ncases):
        p = dict(P3)
        for key in ('kH', 'KX', 'kSTO', 'KO2', 'KS', 'KSTO', 'muH', 'bH', 'bSTO', 'muA', 'KANH4', 'KAO2', 'bA'):
            p[key] = P3[key] * np.exp(rng.uniform(-0.7, 0.7))
        D = 1 / np.exp(rng.uniform(np.log(0.1), np.log(2))); d = 1 / np.exp(rng.uniform(np.log(3), np.log(50)))
        Sin, Xsin, Nin = rng.uniform(20, 400), rng.uniform(20, 400), rng.uniform(10, 80)
        Os = np.geomspace(0.01, 7.9, 400)
        vals = [demand(p, O, D, d, Sin, Xsin, Nin) for O in Os]
        ok = [v for v in vals if v is not None]
        if len(ok) < 10: continue
        stats['casos'] += 1
        dem = np.array([v['dem'] for v in ok]); XH = np.array([v['XH'] for v in ok]); kap = np.array([v['kap'] for v in ok])
        stats['dem_mono' if np.all(np.diff(dem) > 0) else 'dem_no'] += 1
        stats['XH_mono' if (np.all(np.diff(XH) > 0) or np.all(np.diff(XH) < 0)) else 'XH_no'] += 1
        stats['kap_mono' if (np.all(np.diff(kap) > 0) or np.all(np.diff(kap) < 0)) else 'kap_no'] += 1
        if not np.all(np.diff(dem) > 0):
            worst = max(worst, -np.min(np.diff(dem)) / np.max(np.abs(dem)))
    print(stats, " peor caída relativa de la demanda:", worst)
