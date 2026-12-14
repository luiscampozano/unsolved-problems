"""F0 — Comprobación de herramientas (no es parte del resultado).
Busca una tabla 2×2 P(y,g) con predictor 3/4-exacto y elección no degenerada,
y comprueba que entonces P(y|g) SÍ depende de g (caso del apéndice de Wolpert y Benford, p. 20)."""
from z3 import Reals, Solver, And, sat, unsat

zAB, zB = Reals("zAB zB")
a = 3 / 4
s = Solver()
s.add(zAB > 0, zB > 0, zAB + zB == 1)
# tabla del apéndice: P(g=AB,y=AB)=a·zAB, P(g=AB,y=B)=(1-a)·zB, P(g=B,y=AB)=(1-a)·zAB, P(g=B,y=B)=a·zB
# independencia de y respecto de g: P(y=AB|g=AB) = P(y=AB|g=B), multiplicada en cruz
s.add(a * zAB * ((1 - a) * zAB + a * zB) == (1 - a) * zAB * (a * zAB + (1 - a) * zB))
r = s.check()
print("F0 Z3: independencia con elección no degenerada y α=3/4 →", r, "(se espera unsat)")
assert r == unsat
