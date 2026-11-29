"""Rows of a leaf of flux_fm2.py as a homogeneous linear system in the remaining rate constants:
A(y) k > 0, k > 0, plus side conditions on y (polynomials > 0, = 0)."""
import json, sys
import sympy as sp
sys.path.insert(0, "scripts")
import flux_fm2 as F2
from flux_fm import rows_for, fm
PATS = {'1550': (-1, -1, -1), '323': (-1, 1, -1), '933': (-1, -1, 1), '657': (-1, -1, 1), '1568': (-1, -1, -1)}
def leaf(i, want):
    nets = {str(e["id"]): e for e in json.load(open("catalog/classification_r3_n3.json"))}
    Ys, K, phi, psi, rows, side = rows_for(nets[i], PATS[i], 2, -1)
    rows = fm(rows, psi)
    for lv, (r2, sd) in enumerate(F2.leaves(rows, phi, Ys, (side, []))):
        if lv == want:
            ks = list(K.values())
            A = [[sp.expand(r).coeff(k, 1) for k in ks] for r in r2]
            return Ys, ks, A, sd
