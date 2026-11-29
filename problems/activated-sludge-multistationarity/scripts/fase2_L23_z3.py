"""L2.3 con Z3: ¿puede el tanque con kLa fijo y nitrificación–desnitrificación simultáneas tener
dos equilibrios de coexistencia distintos? Cinética ASM1 por defecto; libres d, kappa = kLa·TRH,
S_in, N_in, O_sat. Ecuaciones de fase2_L23_reduced.py multiplicadas por T > 0."""
import sys, z3
from fractions import Fraction as Fr
P = dict(muHm=Fr(6), KS=Fr(20), KOH=Fr('0.2'), KNO=Fr('0.5'), etag=Fr('0.8'), bH=Fr('0.62'), YH=Fr('0.67'),
         muAm=Fr('0.8'), KNH=Fr(1), KOA=Fr('0.4'), bA=Fr('0.05'), YA=Fr('0.24'), iXB=Fr('0.086'))
Q = lambda f: z3.RealVal(f"{Fr(f).numerator}/{Fr(f).denominator}")
d, kap, Sin, Nin, Osat = z3.Reals('d kappa Sin Nin Osat')
mH, mA = Q(P['bH']) + d, Q(P['bA']) + d
c1 = (1 - P['YH']) / (Fr('2.86') * P['YH']); c2 = (1 - P['YH']) / P['YH']; c3 = (Fr('4.57') - P['YA']) / P['YA']
base = [d > 0, kap > 0, Sin > 0, Nin > 0, Osat > 0, Osat <= 20]
def eq(tag):
    O, NO, S, NH = z3.Reals(f'O{tag} NO{tag} S{tag} NH{tag}')
    T = O * (Q(P['KNO']) + NO) + Q(P['etag'] * P['KOH']) * NO
    R = Q(P['YH']) * (Sin - S)
    A = (Nin - NH - Q(P['iXB']) * R) / Q(P['iXB'] + 1 / P['YA'])
    cons = [O > 0, O < Osat, NO > 0, S > 0, S < Sin, NH > 0, A > 0,
            Q(P['muHm']) * S * T == mH * (Q(P['KS']) + S) * (Q(P['KOH']) + O) * (Q(P['KNO']) + NO),
            Q(P['muAm']) * NH * O == mA * (Q(P['KNH']) + NH) * (Q(P['KOA']) + O),
            -NO * T + A / Q(P['YA']) * T - Q(c1) * R * Q(P['etag'] * P['KOH']) * NO == 0,
            kap * (Osat - O) * T - Q(c2) * R * O * (Q(P['KNO']) + NO) - Q(c3) * A * T == 0]
    return (O, NO), cons
(O1, N1), e1 = eq(1); (O2, N2), e2 = eq(2)
s = z3.SolverFor('QF_NRA'); s.set('timeout', int(sys.argv[1]) if len(sys.argv) > 1 else 600000)
s.add(*base, *e1, *e2, z3.Or(O1 < O2, z3.And(O1 == O2, N1 < N2)))
r = s.check(); print("L2.3 dos coexistencias:", r)
if r == z3.sat:
    m = s.model(); print({str(k): m[k].as_decimal(6) for k in m.decls()})
