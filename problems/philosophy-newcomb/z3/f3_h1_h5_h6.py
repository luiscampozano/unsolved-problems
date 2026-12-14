"""H-1 (nota 6 de LZ, p. 5136), H-5 (umbral) y H-6 (escenarios [1] y [2] de WB, §4.3, p. 14)."""
from z3 import Reals, Real, Solver, And, Or, Not, Q, sat, unsat
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from comun import tabla, tabla_alfa, comprobar, PAGO

# H-1: la UE de WB (preprint v3, §2, p. 4) = P(AB)·eu(AB) + P(B)·eu(B), con eu condicional
a, b, c, d, dist = tabla()
UE_WB = 1000 * a + 1001000 * b + 0 * c + 1000000 * d
PAB, PB_ = a + b, c + d
euAB = (1000 * a + 1001000 * b) / PAB
euB = (0 * c + 1000000 * d) / PB_
s = Solver(); s.add(dist, PAB > 0, PB_ > 0, UE_WB != PAB * euAB + PB_ * euB)
comprobar("H-1: UE de WB = mezcla de UE condicionales (ninguna tabla lo viola)", s, unsat)

p = Real("p")
s = Solver(); s.add(p >= 0, p <= 1, p * (-10) + (1 - p) * (-30) == -40)
comprobar("H-1: el -40 del ejemplo de Jeffrey no es la UE de ninguna estrategia", s, unsat)

# H-5: umbral 0,5005
al = Real("al")
ueB = 1000000 * al
ueAB = 1000 * al + 1001000 * (1 - al)
s = Solver(); s.add(al >= 0, al <= 1, Not((ueB > ueAB) == (al > Q(1001, 2000))))
comprobar("H-5: una caja conviene sii alfa > 0,5005", s, unsat)
s = Solver(); s.add(al == Q(1001, 2000), ueB != ueAB)
comprobar("H-5: en alfa = 0,5005 hay empate", s, unsat)
# WB-3: con alfa > 0,5005, la UE del Temeroso es máxima en P(B)=1 (q = P(B))
q = Real("q")
UEq = (1 - q) * ueAB + q * ueB
s = Solver(); s.add(al > Q(1001, 2000), al <= 1, q >= 0, q < 1, UEq >= ueB)
comprobar("WB-3: con alfa > 0,5005, P(B)=1 es el único óptimo", s, unsat)

# WB-5: Realista, para todo P(g) y todo h, h = δ_AB es óptimo
g, h = Reals("g h")  # g = P(g=AB), h = P(y=AB)
UE_R = lambda hh: hh * (1000 * g + 1001000 * (1 - g)) + (1 - hh) * (0 * g + 1000000 * (1 - g))
s = Solver(); s.add(g >= 0, g <= 1, h >= 0, h <= 1, UE_R(h) > UE_R(1))
comprobar("WB-5: en la red del Realista, tomar AB domina", s, unsat)

# H-6 escenario [1]: con predictor perfecto en el soporte, P(g) queda fijada por h=P(y)
zA, zB = Real("zA"), Real("zB")
a, b, c, d = tabla_alfa(1, zA, zB)
s = Solver(); s.add(zA >= 0, zB >= 0, zA + zB == 1, Or(a + c != zA, b + d != zB))
comprobar("H-6 [1]: con predictor perfecto, P(g) = P(y)", s, unsat)
# H-6 escenario [2]: si la conjunta es h(y)·pg(g) y su marginal en y es p, entonces h = p
h1, pg1, p1 = Reals("h1 pg1 p1")
s = Solver(); s.add(h1 >= 0, h1 <= 1, pg1 >= 0, pg1 <= 1, h1 * pg1 + h1 * (1 - pg1) == p1, h1 != p1)
comprobar("H-6 [2]: la intersección es la distribución producto con h = P(y)", s, unsat)
