"""F5 (adenda al pre-registro, §18): teorema del conflicto H-7, H-7b y puente H-8."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from z3 import Reals, Solver, And, Or, Not, Q, sat, unsat
from comun import tabla, tabla_alfa, comprobar

# H-7: pesos arbitrarios (filas que suman 1)
wAa, wAb, wBa, wBb = Reals("wAa wAb wBa wBb")
filas = And(wAa >= 0, wAb >= 0, wBa >= 0, wBb >= 0, wAa + wAb == 1, wBa + wBb == 1)
euAB = 1000 * wAa + 1001000 * wAb
euB = 0 * wBa + 1000000 * wBb
Delta = wBb - wAb
s = Solver(); s.add(filas, Not((euB > euAB) == (Delta > Q(1, 1000))))
comprobar("H-7: UE prefiere B sii Delta > 1/1000", s, unsat)
s = Solver(); s.add(filas, euB - euAB != 1000000 * Delta - 1000)
comprobar("H-7: UE(B) - UE(AB) = 10^6·Delta - 1000", s, unsat)
s = Solver(); s.add(filas, wAb == wBb, euB >= euAB)
comprobar("H-7b: CDT (Delta = 0) nunca prefiere B", s, unsat)

# H-8: Delta de EDT = D / (P(AB)·P(B))
a, b, c, d, dist = tabla()
DeltaEDT = d / (c + d) - b / (a + b)
s = Solver(); s.add(dist, a + b > 0, c + d > 0, DeltaEDT * (a + b) * (c + d) != a * d - b * c)
comprobar("H-8: Delta_EDT·P(AB)·P(B) = D", s, unsat)

# H-7b con la tabla alfa: Delta = 2alfa - 1
al, zA, zB = Reals("al zA zB")
ta, tb, tc, td = tabla_alfa(al, zA, zB)
s = Solver(); s.add(zA > 0, zB > 0, zA + zB == 1, td / (tc + td) - tb / (ta + tb) != 2 * al - 1)
comprobar("H-7b: con la tabla alfa, Delta_EDT = 2alfa - 1", s, unsat)
