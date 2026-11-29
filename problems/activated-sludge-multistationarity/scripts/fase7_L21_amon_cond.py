"""Pendiente 2 (amonificación exacta X_ND → S_ND → S_NH, OD fijo): condición suficiente de unicidad probada en Lean
(`L21_amon_unique`, lean/Sludge/L21Amon.lean):
   a·Q' > (1 − f_P) b_A · [ k_a (S_ND,in + X_ND,in) + e b_H / 4 + k_a e b_A X̄_A ]
con a = m_H/Y_H − (1 − f_P) b_H, m_H = b_H + 1/TRS, Q' = (i_XB + 1/Y_A) m_A − e b_A, m_A = b_A + 1/TRS,
e = i_XB − f_P i_XP, X̄_A = (N_in − N* + S_ND,in + X_ND,in)/Q' (cota de X_A/D). No depende del TRH.
Este script evalúa el cociente LHS/RHS (> 1: unicidad garantizada) para BSM1 y ASM1 por defecto, y en una caja.
Uso: python3 fase7_L21_amon_cond.py [caja N]"""
import sys, numpy as np
from fase2_L21_Nexacto import BSM1
ASM1 = dict(BSM1, muH=6.0, KS=20.0, bH=0.62, muA=0.8, bA=0.2, ka=0.08, YH=0.67, YA=0.24, kh=3.0, KX=0.03)

def ratio(p, d, Nin, SNDin, XNDin):
    m, mA = p['bH'] + d, p['bA'] + d
    if p['muA'] <= mA: return np.nan
    Ns = p['KNH'] * mA / (p['muA'] - mA)
    e = p['iXB'] - p['fP'] * p['iXP']; Qp = (p['iXB'] + 1 / p['YA']) * mA - e * p['bA']
    a = m / p['YH'] - (1 - p['fP']) * p['bH']
    XA = max(Nin - Ns + SNDin + XNDin, 0) / Qp
    return a * Qp / ((1 - p['fP']) * p['bA'] * (p['ka'] * (SNDin + XNDin + e * p['bA'] * XA) + e * p['bH'] / 4))

if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'caja':
        rng = np.random.default_rng(0); N = int(sys.argv[2]); r = []
        for _ in range(N):
            p = {k: v * np.exp(rng.uniform(-0.5, 0.5)) for k, v in BSM1.items()}
            p['YH'] = rng.uniform(0.55, 0.72); p['YA'] = rng.uniform(0.2, 0.27); p['fP'] = rng.uniform(0.05, 0.1)
            r.append(ratio(p, 1 / rng.uniform(3, 30), rng.uniform(20, 60), rng.uniform(2, 15), rng.uniform(4, 25)))
        r = np.array(r); r = r[np.isfinite(r)]
        print(f"caja (parámetros BSM1 ×e^±0,5, TRS 3–30 d): {len(r)} casos, condición cumplida en {np.mean(r > 1):.1%}, cociente mínimo {r.min():.3f}")
    else:
        for nom, p, inf in (("BSM1", BSM1, (31.6, 7.0, 10.6)), ("ASM1", ASM1, (31.6, 7.0, 10.6))):
            print(nom, " ".join(f"TRS {s}: {ratio(p, 1 / s, *inf):.2f}" for s in (3, 5, 10, 15, 20, 30, 50, 100)))
