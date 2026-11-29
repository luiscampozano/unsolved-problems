"""Fase 3: ASM1 completo (8 procesos, 12 estados sin alcalinidad) en un tanque con sedimentador ideal,
recirculación implícita (TRS ≠ TRH) y purga. Parámetros y afluente medio del BSM1 (15 °C).

Detector de biestabilidad: para cada (TRS, kLa) se integra desde tres condiciones iniciales muy distintas
(lodo maduro; lodo sin nitrificantes; casi sin biomasa) y se comparan los estados finales.
Si dos terminan en estados distintos y cada uno es estable (autovalores del jacobiano), hay biestabilidad.
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp

P = dict(muH=4.0, KS=10.0, KOH=0.2, KNO=0.5, bH=0.3, etag=0.8, etah=0.8, kh=3.0, KX=0.1,
         muA=0.5, KNH=1.0, bA=0.05, KOA=0.4, ka=0.05, YH=0.67, YA=0.24, fP=0.08, iXB=0.08, iXP=0.06, Osat=8.0)
NAMES = ['SI', 'SS', 'XI', 'XS', 'XBH', 'XBA', 'XP', 'SO', 'SNO', 'SNH', 'SND', 'XND']
SOL = np.array([1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0], bool)
BSM1_IN = np.array([30, 69.5, 51.2, 202.32, 28.17, 0, 0, 0, 0, 31.56, 6.95, 10.59])


def rates(y, p=P):
    SI, SS, XI, XS, XBH, XBA, XP, SO, SNO, SNH, SND, XND = np.maximum(y, 0)
    sO = SO / (p['KOH'] + SO); iO = p['KOH'] / (p['KOH'] + SO); sNO = SNO / (p['KNO'] + SNO)
    sS = SS / (p['KS'] + SS)
    r1 = p['muH'] * sS * sO * XBH
    r2 = p['muH'] * sS * iO * sNO * p['etag'] * XBH
    r3 = p['muA'] * SNH / (p['KNH'] + SNH) * SO / (p['KOA'] + SO) * XBA
    r4 = p['bH'] * XBH
    r5 = p['bA'] * XBA
    r6 = p['ka'] * SND * XBH
    hyd = p['kh'] * XS * XBH / (p['KX'] * XBH + XS) if XBH + XS > 0 else 0.0
    r7 = hyd * (sO + p['etah'] * iO * sNO)
    r8 = r7 * XND / XS if XS > 1e-12 else 0.0
    YH, YA = p['YH'], p['YA']
    return np.array([
        0.0,
        -(r1 + r2) / YH + r7,
        0.0,
        (1 - p['fP']) * (r4 + r5) - r7,
        r1 + r2 - r4,
        r3 - r5,
        p['fP'] * (r4 + r5),
        -(1 - YH) / YH * r1 - (4.57 - YA) / YA * r3,
        -(1 - YH) / (2.86 * YH) * r2 + r3 / YA,
        -p['iXB'] * (r1 + r2) - (p['iXB'] + 1 / YA) * r3 + r6,
        -r6 + r8,
        (p['iXB'] - p['fP'] * p['iXP']) * (r4 + r5) - r8])


def rhs(t, y, D, d, kla, yin):
    rem = np.where(SOL, D, d)
    f = D * yin - rem * y + rates(y)
    f[7] += kla * (P['Osat'] - y[7])
    return f


def jac(y, *a):
    f0 = rhs(0, y, *a); n = len(y); J = np.zeros((n, n))
    for j in range(n):
        yy = y.copy(); h = 1e-6 * max(1, abs(yy[j])); yy[j] += h
        J[:, j] = (rhs(0, yy, *a) - f0) / h
    return J


def settle(y0, D, d, kla, yin, T=None):
    T = T or max(400, 25 / d)
    s = solve_ivp(rhs, (0, T), y0, args=(D, d, kla, yin), method='LSODA', rtol=1e-8, atol=1e-8)
    y = np.maximum(s.y[:, -1], 0)
    return y, np.max(np.abs(rhs(0, y, D, d, kla, yin)))


def starts(yin):
    a = yin.copy(); a[[1, 3, 4, 5, 7, 8, 9]] = [2, 50, 2500, 150, 2, 10, 1]       # lodo maduro
    b = yin.copy(); b[[1, 3, 4, 5, 7, 8, 9]] = [5, 50, 2500, 1e-3, 0.05, 0, 30]   # sin nitrificantes
    c = yin.copy(); c[[4, 5]] = [0.05, 1e-3]                                      # casi sin biomasa
    return {'maduro': a, 'sin_nitrif': b, 'sin_biomasa': c}


def scan(yin, HRT=0.25, SRTs=(2, 4, 8, 15, 30), klas=(10, 20, 40, 80, 160, 240), label=''):
    D = 1 / HRT
    out = []
    for SRT in SRTs:
        for kla in klas:
            fin = {k: settle(v, D, 1 / SRT, kla, yin) for k, v in starts(yin).items()}
            ys = [v[0] for v in fin.values()]
            distinct = []
            for y in ys:
                if not any(np.allclose(y, z, rtol=1e-3, atol=1e-2) for z in distinct):
                    distinct.append(y)
            stab = [max(np.linalg.eigvals(jac(y, D, 1 / SRT, kla, yin)).real) < 0 for y in distinct]
            tag = 'BIESTABLE' if sum(stab) >= 2 else ''
            out.append((SRT, kla, len(distinct), stab))
            print(f"{label} TRS={SRT:>4} kLa={kla:>4}: {len(distinct)} final(es) "
                  + " | ".join(f"XBH={y[4]:.0f} XBA={y[5]:.1f} SO={y[7]:.2f} SNH={y[9]:.2f} {'E' if s else 'I'}" for y, s in zip(distinct, stab))
                  + f" {tag}", flush=True)
    return out


if __name__ == '__main__':
    which = sys.argv[1] if len(sys.argv) > 1 else 'bsm1'
    if which == 'bsm1':
        scan(BSM1_IN, label='[BSM1]')
    elif which == 'particulado':
        # afluente particulado sin biomasa ni S_S (tipo digestor aerobio / alimentación muy particulada)
        yin = BSM1_IN.copy(); yin[1] = 0.0; yin[4] = 0.0; yin[3] = 400.0
        scan(yin, label='[particulado]')
    elif which == 'bsm1_sin_XBH':
        yin = BSM1_IN.copy(); yin[4] = 0.0
        scan(yin, label='[BSM1 sin XBH,in]')
