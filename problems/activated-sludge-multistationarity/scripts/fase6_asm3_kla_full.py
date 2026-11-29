"""Pendiente 1: ¿biestabilidad real en ASM3 completo (sin procesos anóxicos) con kLa fijo?
Caso hallado por fase6_asm3_kla_q.py. Se anulan i_N,SS e i_N,XS para que el balance de N coincida con la reducción.
Se buscan estados estacionarios con Newton desde muchos arranques y se clasifican por autovalores del jacobiano."""
import numpy as np, warnings, sys
warnings.filterwarnings('ignore')
from scipy.integrate import solve_ivp
from scipy.optimize import fsolve
import fase4_asm3_full as F
case = {"kH": 1.4807, "KX": 2.0755, "kSTO": 10.316, "KO2": 0.0922, "KS": 1.0743, "KSTO": 1.9627, "muH": 0.9773,
        "bHO2": 0.3939, "bSTOO2": 0.3731, "muA": 0.8205, "KANH4": 0.938, "KAO2": 0.4213, "bAO2": 0.2825,
        "YSTOO2": 0.7432, "YHO2": 0.6027, "YA": 0.2841}
d, Sin, Xsin, Nin = 0.06083444720007611, 17.475348963695353, 375.6907288624363, 9.67505135234073
import os
F.P.update(case); F.P.update(etaNOX=0.0, bHNOX=0.0, bSTONOX=0.0, bANOX=0.0, KNH4=1e-6, iNSS=0.0, iNXS=0.0)
if os.environ.get('ASM3_COMPLETO'):   # con N en S_S y X_S y procesos anóxicos de ASM3 por defecto
    F.P.update(etaNOX=0.6, bHNOX=0.1, bSTONOX=0.1, bANOX=0.05, KNH4=0.01, iNSS=0.03, iNXS=0.04)
F.NU = F.stoich(F.P)
D = 4.0
yin = np.array([0, 0, Sin, Nin, 0, 0, Xsin, float(os.environ.get('XHIN', 0)), 0, 0], float)   # XHIN: siembra de heterótrofos

def estados(kla, nstart=60, seed=0):
    rng = np.random.default_rng(seed); sols = []
    for _ in range(nstart):
        y0 = np.exp(rng.uniform(np.log([0.005, 1e-3, 0.01, 0.01, 1e-3, 1e-3, 1, 10, 1, 1e-3]),
                                np.log([7.9, 1e-3, 15, 10, 10, 1e-3, 3000, 3000, 3000, 300])))
        if rng.random() < 0.3: y0[9] = 0.0
        s = solve_ivp(F.rhs, (0, 400), y0, args=(D, d, kla, yin), method='LSODA', rtol=1e-8, atol=1e-9)
        z, info, ier, _ = fsolve(lambda y: F.rhs(0, y, D, d, kla, yin), s.y[:, -1], full_output=True, xtol=1e-13)
        if ier != 1 or np.any(z < -1e-8) or np.max(np.abs(F.rhs(0, z, D, d, kla, yin))) > 1e-6: continue
        if not any(np.allclose(z, w, rtol=1e-5, atol=1e-6) for w in sols): sols.append(z)
    out = []
    for z in sols:
        lam = np.linalg.eigvals(F.jac(z, D, d, kla, yin)); out.append((z, np.max(lam.real)))
    return sorted(out, key=lambda t: t[0][0])

if __name__ == '__main__':
    for kla in [float(a) for a in sys.argv[1:]] or [70, 92.4, 115]:
        print(f"kLa = {kla} d⁻¹ (TRH 6 h, TRS {1/d:.1f} d):")
        E = estados(kla)
        for z, re in E:
            print(f"   O={z[0]:.4f} S_S={z[2]:.3f} N={z[3]:.3f} X_S={z[6]:.1f} X_H={z[7]:.1f} X_STO={z[8]:.1f} X_A={z[9]:.3f} "
                  f"{'ESTABLE' if re < 0 else 'inestable'} (máx Re λ = {re:.2e})")
        print(f"   → {sum(re < 0 for _, re in E)} estados estables; sólidos máx = {max(z[6] + z[7] + z[8] + z[9] for z, _ in E):.0f} g DQO/m³")
