"""H-4: lema del apéndice de WB (preprint v3, p. 20), con alfa simbólico.
Independencia de y respecto de g, escrita sin dividir: P(AB,ab)·P(g=b) = P(AB,b)·P(g=ab) y la de y=B."""
from z3 import Reals, Solver, And, Q, sat, unsat
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from comun import tabla_alfa, comprobar

al, zA, zB = Reals("al zA zB")
a, b, c, d = tabla_alfa(al, zA, zB)
Pab, Pb = a + c, b + d
indep = And(a * Pb == b * Pab, c * Pb == d * Pab)
base = And(al > Q(1, 2), al <= 1, zA >= 0, zB >= 0, zA + zB == 1)

s = Solver(); s.add(base, indep, zA > 0, zB > 0)
comprobar("H-4: alfa en (1/2,1], independencia y elección mixta -> imposible", s, unsat)

s = Solver(); s.add(base, indep, zA == 1)
comprobar("H-4 control: con elección pura sí hay independencia (modelo)", s, sat)

s = Solver(); s.add(al == Q(1, 2), zA > 0, zB > 0, zA + zB == 1, indep)
comprobar("H-4 control: con alfa = 1/2 (predictor al azar) también hay independencia", s, sat)
