"""H-2a y H-2b: la prueba de Li y Zenker (Synthese 2021, §5, pp. 5139-5140).
(5) P(C|F)=P(C) para todo F con P(F)>0;  (6) existe (C,F) con P(C)>0 y P(F|C) != P(F).
Ambas escritas en producto cruzado (sin dividir)."""
from z3 import Reals, Solver, And, Or, Implies, Not, Q, sat, unsat
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from comun import tabla, tabla_alfa, comprobar

def premisas(a, b, c, d):
    PC = {"AB": a + b, "B": c + d}; PF = {"ab": a + c, "b": b + d}
    J = {("AB", "ab"): a, ("AB", "b"): b, ("B", "ab"): c, ("B", "b"): d}
    p5 = And([Implies(PF[f] > 0, J[(cc, f)] == PC[cc] * PF[f]) for cc in PC for f in PF])
    p6 = Or([And(PC[cc] > 0, J[(cc, f)] != PC[cc] * PF[f]) for cc in PC for f in PF])
    return p5, p6

# H-2a: elección pura (P(C=B)=1) y predictor perfecto (alfa=1)
a, b, c, d = tabla_alfa(1, 0, 1)
p5, p6 = premisas(a, b, c, d)
s = Solver(); s.add(p5)
comprobar("H-2a: con elección pura y predictor perfecto, (5) es verdadera", s, sat)
s = Solver(); s.add(p6)
comprobar("H-2a: con elección pura y predictor perfecto, (6) es FALSA", s, unsat)

# H-2a general: para cualquier alfa en (1/2,1] y elección pura, (6) falla
al = Reals("al")[0]
a, b, c, d = tabla_alfa(al, 0, 1)
p5, p6 = premisas(a, b, c, d)
s = Solver(); s.add(al > Q(1, 2), al <= 1, p6)
comprobar("H-2a: con elección pura, (6) falla para todo alfa en (1/2,1]", s, unsat)

# H-2b: elección mixta 0<P(C)<1, exactitud alfa>1/2: (5) imposible
al, zA, zB = Reals("al zA zB")
a, b, c, d = tabla_alfa(al, zA, zB)
p5, p6 = premisas(a, b, c, d)
s = Solver(); s.add(al > Q(1, 2), al <= 1, zA > 0, zB > 0, zA + zB == 1, p5)
comprobar("H-2b: elección mixta + exactitud > 1/2 contradice (5)", s, unsat)

# Paso (4) de LZ en una tabla cualquiera con marginales positivas: (5) <-> no-(6)
a, b, c, d, dist = tabla()
p5, p6 = premisas(a, b, c, d)
s = Solver(); s.add(dist, a + b > 0, c + d > 0, a + c > 0, b + d > 0, p5, p6)
comprobar("LZ (3)-(8'): con marginales positivas, (5) y (6) son contradictorias", s, unsat)
