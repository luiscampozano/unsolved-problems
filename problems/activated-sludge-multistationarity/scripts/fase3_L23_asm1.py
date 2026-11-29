"""¿Sobrevive la biestabilidad de L2.3 en ASM1 completo (muerte–regeneración, hidrólisis, amonificación,
desnitrificación)? Un tanque, kLa fijo, sedimentador ideal. Se toman los parámetros del caso adversarial
'caja 2' (b_H = 1,89 d⁻¹ como b_H de muerte–regeneración, comparable a la calibración publicada de 1,82)
y se prueban afluentes sin y con biomasa heterótrofa. Arranques aleatorios, integración 6.000 d."""
import sys, numpy as np, warnings
warnings.filterwarnings('ignore')
from scipy.integrate import solve_ivp
import fase3_asm1_full as F
case = dict(muH=3.003, KS=17.31135, KOH=0.19848, KNO=0.3936, etag=0.60275, bH=1.89335, YH=0.73995,
            muA=0.77333, KNH=0.66332, KOA=0.40369, bA=0.05038, YA=0.20272, iXB=0.08954)
op = dict(Sin=250.3232, Nin=12.1357, SRT=59.5494, HRT=0.2769, kla=19.2974)
F.P.update(case)
D, d = 1 / op['HRT'], 1 / op['SRT']
for label, xbh_in, xs_in in [("afluente sin X_BH ni X_S", 0.0, 0.0), ("con X_S = 100", 0.0, 100.0),
                             ("con X_BH = 1", 1.0, 0.0), ("con X_BH = 28 (BSM1)", 28.17, 0.0)]:
    yin = np.zeros(12); yin[1] = op['Sin']; yin[9] = op['Nin']; yin[4] = xbh_in; yin[3] = xs_in
    rng = np.random.default_rng(1); fins = []
    for t in range(6):
        y0 = yin.copy()
        y0[[1, 3, 4, 5, 7, 8, 9]] = [rng.uniform(1, op['Sin']), rng.uniform(1, 500), np.exp(rng.uniform(0, np.log(3000))),
                                     np.exp(rng.uniform(np.log(0.1), np.log(300))), rng.uniform(0.01, 4), rng.uniform(0.1, 20), rng.uniform(0.1, op['Nin'])]
        s = solve_ivp(F.rhs, (0, 6000), y0, args=(D, d, op['kla'], yin), method='LSODA', rtol=1e-9, atol=1e-10)
        fins.append(np.maximum(s.y[:, -1], 0))
    distinct = []
    for y in fins:
        if not any(np.allclose(y, z, rtol=1e-3, atol=1e-2) for z in distinct): distinct.append(y)
    st = [max(np.linalg.eigvals(F.jac(y, D, d, op['kla'], yin)).real) for y in distinct]
    print(f"{label}: {len(distinct)} estado(s): " + " | ".join(
        f"XBH={y[4]:.1f} XBA={y[5]:.1f} SO={y[7]:.3f} SNO={y[8]:.2f} SS={y[1]:.1f} λmáx={l:+.4f}" for y, l in zip(distinct, st)))
