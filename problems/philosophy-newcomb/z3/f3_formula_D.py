"""Fórmula propia (Claude, 14-dic-2026): en toda tabla 2x2, cada celda se aparta del
producto de sus marginales exactamente en ±D, con D = a·d − b·c.
Y con un predictor de exactitud alfa: D = (2·alfa − 1)·zAB·zB."""
from z3 import Reals, Solver, Or, Not, And, unsat
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from comun import tabla, tabla_alfa, comprobar

a, b, c, d, dist = tabla()
D = a * d - b * c
PAB, PB_, Pab, Pb = a + b, c + d, a + c, b + d
s = Solver(); s.add(dist)
s.add(Or(a - PAB * Pab != D, b - PAB * Pb != -D, c - PB_ * Pab != -D, d - PB_ * Pb != D))
comprobar("Celdas = producto de marginales ± D (ninguna tabla lo viola)", s, unsat)

al, zA, zB = Reals("al zA zB")
ta = tabla_alfa(al, zA, zB)
s = Solver(); s.add(zA >= 0, zB >= 0, zA + zB == 1)
s.add(ta[0] * ta[3] - ta[1] * ta[2] != (2 * al - 1) * zA * zB)
comprobar("Con exactitud alfa: D = (2alfa-1)·zAB·zB", s, unsat)
