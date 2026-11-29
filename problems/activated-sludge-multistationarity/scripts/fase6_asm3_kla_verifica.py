"""Pendiente 1: verificar en ASM3 completo (fase4_asm3_full.py, sin procesos anóxicos) un caso con q no monótona:
buscar kLa con 3 soluciones de kLa = q(O) y simular desde los estados predichos."""
import numpy as np, warnings
warnings.filterwarnings('ignore')
from scipy.integrate import solve_ivp
from fase6_asm3_kla import P3, demand
from fase6_asm3_kla_q import qcurve
import fase4_asm3_full as F
case = {"kH": 1.4807, "KX": 2.0755, "kSTO": 10.316, "KO2": 0.0922, "KS": 1.0743, "KSTO": 1.9627, "muH": 0.9773,
        "bH": 0.3939, "bSTO": 0.3731, "muA": 0.8205, "KANH4": 0.938, "KAO2": 0.4213, "bA": 0.2825, "YSTO": 0.7432,
        "YH": 0.6027, "YA": 0.2841}
d, Sin, Xsin, Nin = 0.06083444720007611, 17.475348963695353, 375.6907288624363, 9.67505135234073
p = dict(P3, **case)
Os, q = qcurve(p, d, Sin, Xsin, Nin, n=6000)       # q con D = 1; q real = D·q
f = np.isfinite(q); Of, qf = Os[f], q[f]
dq = np.diff(qf); i_max = np.where((dq[:-1] > 0) & (dq[1:] <= 0))[0]; i_min = np.where((dq[:-1] < 0) & (dq[1:] >= 0))[0]
print(f"q(O) con D = 1: máximos locales en O = {[round(Of[i+1],4) for i in i_max]}, mínimos en {[round(Of[i+1],4) for i in i_min]}")
D = 4.0                                              # TRH 6 h (el número de equilibrios no depende de D)
qmax, qmin = qf[i_max[0] + 1] * D, qf[i_min[0] + 1] * D
kla = 0.5 * (qmax + qmin)
roots = [Of[j] for j in range(len(qf) - 1) if np.sign(qf[j] * D - kla) != np.sign(qf[j + 1] * D - kla)]
print(f"con TRH 6 h: kLa entre {qmin:.3f} y {qmax:.3f} da 3 soluciones; tomo kLa = {kla:.3f} → O = {[round(r, 4) for r in roots]}")
# ASM3 completo sin procesos anóxicos
F.P.update(dict(kH=p['kH'], KX=p['KX'], kSTO=p['kSTO'], KO2=p['KO2'], KS=p['KS'], KSTO=p['KSTO'], muH=p['muH'],
                bHO2=p['bH'], bSTOO2=p['bSTO'], muA=p['muA'], KANH4=p['KANH4'], KAO2=p['KAO2'], bAO2=p['bA'],
                YSTOO2=p['YSTO'], YHO2=p['YH'], YA=p['YA'], etaNOX=0.0, bHNOX=0.0, bSTONOX=0.0, bANOX=0.0, KNH4=1e-6))
F.NU = F.stoich(F.P)
yin = np.array([0, 0, Sin, Nin, 0, 0, Xsin, 0, 0, 0], float)
finals = []
for O0 in roots:
    v = demand(p, O0, D, d, Sin, Xsin, Nin)
    y0 = np.array([O0, 0, v['S'], v['N'], 1.0, 0, v['Xs'], v['XH'], v['Xsto'], v['XA']])
    s = solve_ivp(F.rhs, (0, 6000), y0, args=(D, d, kla, yin), method='LSODA', rtol=1e-10, atol=1e-10)
    z = s.y[:, -1]; finals.append(z)
    print(f"  arranque en el predicho O={O0:.4f} (X_H={v['XH']:.1f}, X_A={v['XA']:.1f}) → final O={z[0]:.4f} X_H={z[7]:.1f} X_A={z[9]:.2f} S={z[2]:.3f}")
