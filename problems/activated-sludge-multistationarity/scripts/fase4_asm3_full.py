"""Fase 4: ASM3 completo (Gujer et al. 1999; 12 procesos sin alcalinidad) en un tanque con kLa fijo y
sedimentador ideal. Búsqueda de biestabilidad con arranques aleatorios.

Estados: SO, SI, SS, SNH, SNOX, XI, XS, XH, XSTO, XA.  Parámetros a 20 °C (Gujer et al. 1999).
Uso: python3 fase4_asm3_full.py TRH [afluente: tipico|particulado|sin_XH]
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp

P = dict(kH=3.0, KX=1.0, kSTO=5.0, etaNOX=0.6, KO2=0.2, KNOX=0.5, KS=2.0, KSTO=1.0, muH=2.0, KNH4=0.01,
         bHO2=0.2, bHNOX=0.1, bSTOO2=0.2, bSTONOX=0.1, muA=1.0, KANH4=1.0, KAO2=0.5, bAO2=0.15, bANOX=0.05,
         YSTOO2=0.85, YSTONOX=0.80, YHO2=0.63, YHNOX=0.54, YA=0.24, fXI=0.2,
         iNSI=0.01, iNSS=0.03, iNXI=0.02, iNXS=0.04, iNBM=0.07, Osat=8.0)
NAMES = ['SO', 'SI', 'SS', 'SNH', 'SNOX', 'XI', 'XS', 'XH', 'XSTO', 'XA']
SOL = np.array([1, 1, 1, 1, 1, 0, 0, 0, 0, 0], bool)
INFL = {'tipico': np.array([0, 30, 60, 25, 0, 25, 150, 30, 0, 0], float),
        'particulado': np.array([0, 30, 0, 25, 0, 25, 300, 0, 0, 0], float),
        'sin_XH': np.array([0, 30, 60, 25, 0, 25, 150, 0, 0, 0], float)}


def rates(y, p=P):
    SO, SI, SS, SNH, SNOX, XI, XS, XH, XSTO, XA = np.maximum(y, 0)
    sO = SO / (p['KO2'] + SO); iO = p['KO2'] / (p['KO2'] + SO); sNO = SNOX / (p['KNOX'] + SNOX)
    sS = SS / (p['KS'] + SS); sNH = SNH / (p['KNH4'] + SNH)
    gSTO = XSTO / (p['KSTO'] * XH + XSTO) if XH + XSTO > 0 else 0.0
    r = np.zeros(12)
    r[0] = p['kH'] * XS * XH / (p['KX'] * XH + XS) if XH + XS > 0 else 0.0
    r[1] = p['kSTO'] * sO * sS * XH
    r[2] = p['kSTO'] * p['etaNOX'] * iO * sNO * sS * XH
    r[3] = p['muH'] * sO * sNH * gSTO * XH
    r[4] = p['muH'] * p['etaNOX'] * iO * sNO * sNH * gSTO * XH
    r[5] = p['bHO2'] * sO * XH
    r[6] = p['bHNOX'] * iO * sNO * XH
    r[7] = p['bSTOO2'] * sO * XSTO
    r[8] = p['bSTONOX'] * iO * sNO * XSTO
    sAO = SO / (p['KAO2'] + SO); iAO = p['KAO2'] / (p['KAO2'] + SO)
    r[9] = p['muA'] * sAO * SNH / (p['KANH4'] + SNH) * XA
    r[10] = p['bAO2'] * sAO * XA
    r[11] = p['bANOX'] * iAO * sNO * XA
    return r


def stoich(p=P):
    # columnas: SO, SI, SS, SNH, SNOX, XI, XS, XH, XSTO, XA
    n = np.zeros((12, 10)); f = p['fXI']; dN = p['iNBM'] - f * p['iNXI']
    n[0, [6, 2, 3]] = [-1, 1, p['iNXS'] - p['iNSS']]
    n[1, [2, 8, 0, 3]] = [-1, p['YSTOO2'], -(1 - p['YSTOO2']), p['iNSS']]
    n[2, [2, 8, 4, 3]] = [-1, p['YSTONOX'], -(1 - p['YSTONOX']) / 2.86, p['iNSS']]
    n[3, [7, 8, 0, 3]] = [1, -1 / p['YHO2'], -(1 / p['YHO2'] - 1), -p['iNBM']]
    n[4, [7, 8, 4, 3]] = [1, -1 / p['YHNOX'], -(1 / p['YHNOX'] - 1) / 2.86, -p['iNBM']]
    n[5, [7, 5, 0, 3]] = [-1, f, -(1 - f), dN]
    n[6, [7, 5, 4, 3]] = [-1, f, -(1 - f) / 2.86, dN]
    n[7, [8, 0]] = [-1, -1]
    n[8, [8, 4]] = [-1, -1 / 2.86]
    n[9, [9, 3, 4, 0]] = [1, -(p['iNBM'] + 1 / p['YA']), 1 / p['YA'], -(4.57 - p['YA']) / p['YA']]
    n[10, [9, 5, 0, 3]] = [-1, f, -(1 - f), dN]
    n[11, [9, 5, 4, 3]] = [-1, f, -(1 - f) / 2.86, dN]
    return n


NU = stoich()


def rhs(t, y, D, d, kla, yin):
    rem = np.where(SOL, D, d)
    f = D * yin - rem * y + rates(y) @ NU
    f[0] += kla * (P['Osat'] - y[0])
    return f


def jac(y, *a):
    f0 = rhs(0, y, *a); n = len(y); J = np.zeros((n, n))
    for j in range(n):
        yy = y.copy(); h = 1e-6 * max(1, abs(yy[j])); yy[j] += h
        J[:, j] = (rhs(0, yy, *a) - f0) / h
    return J


if __name__ == '__main__':
    HRT = float(sys.argv[1]); which = sys.argv[2] if len(sys.argv) > 2 else 'tipico'
    yin = INFL[which]; D = 1 / HRT
    rng = np.random.default_rng(int(HRT * 1000))
    for SRT in (3, 6, 10, 20, 40):
        d = 1 / SRT
        for kla in (5, 15, 30, 60, 120, 240):
            fins = []
            for _ in range(5):
                y0 = yin.copy()
                y0[[0, 2, 3, 4, 6, 7, 8, 9]] = np.exp(rng.uniform(np.log([0.01, 0.1, 0.1, 0.01, 1, 0.1, 0.1, 1e-3]),
                                                                   np.log([8, 200, 60, 40, 3000, 6000, 1000, 600])))
                s = solve_ivp(rhs, (0, max(1500, 60 * SRT)), y0, args=(D, d, kla, yin), method='LSODA', rtol=1e-8, atol=1e-9)
                fins.append(np.maximum(s.y[:, -1], 0))
            distinct = []
            for y in fins:
                if not any(np.allclose(y, z, rtol=1e-3, atol=1e-2) for z in distinct): distinct.append(y)
            st = [max(np.linalg.eigvals(jac(y, D, d, kla, yin)).real) < 0 for y in distinct]
            print(f"[{which}] TRH={HRT} TRS={SRT} kLa={kla}: {len(distinct)} final(es), estables={sum(st)} "
                  + " | ".join(f"XH={y[7]:.0f} XA={y[9]:.1f} SO={y[0]:.3f} SNH={y[3]:.2f}" for y in distinct)
                  + ("  BIESTABLE" if sum(st) >= 2 else ""), flush=True)
