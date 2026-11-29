"""Fase 2, L2.2 con Z3 (aritmética real no lineal, decisión completa).

Parámetros cinéticos ASM1 fijos (racionales); libres: d = 1/TRS, kappa = kLa·TRH, S_in, N_in (y O_sat).
Consulta A: ¿existen dos equilibrios de coexistencia distintos?
Consulta B: ¿existe un equilibrio de coexistencia y, a la vez, un estado solo-heterótrofos
            que los nitrificantes no pueden invadir (biestabilidad "nitrifica / no nitrifica")?
unsat = imposible para TODO valor de los parámetros libres.
Uso: python3 fase2_L22_z3.py [iXB]   (por defecto 0.086)
"""
import sys
import z3
from fractions import Fraction as Fr

iXB = Fr(sys.argv[1]) if len(sys.argv) > 1 else Fr('0.086')
P = dict(muHm=Fr(6), KS=Fr(20), KOH=Fr('0.2'), bH=Fr('0.62'), YH=Fr('0.67'),
         muAm=Fr('0.8'), KNH=Fr(1), KOA=Fr('0.4'), bA=Fr('0.05'), YA=Fr('0.24'), iXB=iXB)
Q = lambda f: z3.RealVal(f"{f.numerator}/{f.denominator}")
beta = (Fr('4.57') - P['YA']) / (1 + P['iXB'] * P['YA'])
gamma = (1 - P['YH']) - beta * P['iXB'] * P['YH']
print(f"iXB = {float(iXB)}, beta = {float(beta):.4f}, gamma = {float(gamma):.4f}")

d, kap, Sin, Nin, Osat = z3.Reals('d kappa Sin Nin Osat')
mH, mA = Q(P['bH']) + d, Q(P['bA']) + d
base = [d > 0, kap > 0, Sin > 0, Nin > 0, Osat > 0, Osat <= 20]


def coex(O, S, N):
    return [O > 0, O < Osat, S > 0, N > 0, S < Sin,
            Q(P['muHm']) * S * O == mH * (Q(P['KS']) + S) * (Q(P['KOH']) + O),
            Q(P['muAm']) * N * O == mA * (Q(P['KNH']) + N) * (Q(P['KOA']) + O),
            (Nin - N) - Q(P['iXB'] * P['YH']) * (Sin - S) > 0,
            kap * (Osat - O) == Q(gamma) * (Sin - S) + Q(beta) * (Nin - N)]


def run(name, cons, timeout=120000):
    s = z3.SolverFor('QF_NRA'); s.set('timeout', timeout); s.add(*cons)
    r = s.check()
    print(f"{name}: {r}")
    if r == z3.sat:
        m = s.model()
        print("   ", {str(k): m[k].as_decimal(6) for k in m.decls()})
    return r


O1, S1, N1, O2, S2, N2 = z3.Reals('O1 S1 N1 O2 S2 N2')
import os
TB = int(os.environ.get("Z3_TIMEOUT_B", "120000"))
if os.environ.get("ONLY_B") != "1":
    run("A: dos coexistencias", base + coex(O1, S1, N1) + coex(O2, S2, N2) + [O1 < O2])

O0, S0 = z3.Reals('O0 S0')
N0 = Nin - Q(P['iXB'] * P['YH']) * (Sin - S0)
honly = [O0 > 0, O0 < Osat, S0 > 0, S0 < Sin,
         Q(P['muHm']) * S0 * O0 == mH * (Q(P['KS']) + S0) * (Q(P['KOH']) + O0),
         kap * (Osat - O0) == Q(1 - P['YH']) * (Sin - S0),
         z3.Or(N0 <= 0, Q(P['muAm']) * N0 * O0 <= mA * (Q(P['KNH']) + N0) * (Q(P['KOA']) + O0))]
run("B: coexistencia + solo-heterótrofos no invadible", base + coex(O1, S1, N1) + honly, timeout=TB)
