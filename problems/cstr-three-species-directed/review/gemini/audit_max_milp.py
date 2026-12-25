#!/usr/bin/env python3
"""Independent verification of:
1. Claim F: max reactions (48) and max reversible pairs (15) without atoms using scipy HiGHS MILP.
2. Nondegeneracy claim: all 1,292 atoms have a witness (from atomos.json or nodegenerados.json)
   with det J(x) != 0 and det J(y) != 0 in exact rational arithmetic.
Imports NOTHING from scripts/.
"""
import itertools
import json
import os
from fractions import Fraction as F

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
CAT = os.path.join(ROOT, "catalog")

CX = [(a, b, c) for a in range(3) for b in range(3) for c in range(3) if a + b + c <= 2]
CX.sort(key=lambda t: (sum(t), -t[0], -t[1], -t[2]))
RX = [
    (s, d)
    for s in CX
    for d in CX
    if s != d and not (sum(s) == 0 and sum(d) == 1) and not (sum(s) == 1 and sum(d) == 0)
]
RX_IDX = {r: i for i, r in enumerate(RX)}
DL = [tuple(d[i] - s[i] for i in range(3)) for s, d in RX]
PERMS = list(itertools.permutations(range(3)))
P_RX = [
    [RX_IDX[(tuple(s[p[i]] for i in range(3)), tuple(d[p[i]] for i in range(3)))] for s, d in RX]
    for p in PERMS
]

atoms = json.load(open(os.path.join(CAT, "atomos.json")))
rev_min = json.load(open(os.path.join(CAT, "reversibles_min.json")))
nd_list = json.load(open(os.path.join(CAT, "nodegenerados.json")))
nd_map = {x["id"]: x for x in nd_list}

# 1. Verify nondegeneracy of all 1,292 atoms with exact Fractions
def mono(z, c):
    return (z[0] ** c[0]) * (z[1] ** c[1]) * (z[2] ** c[2])

def dmono(z, c, j):
    if c[j] == 0:
        return F(0)
    res = F(c[j])
    for i in range(3):
        ex = c[i] - (1 if i == j else 0)
        if ex > 0:
            res *= z[i] ** ex
    return res

def det3(J):
    return (
        J[0][0] * (J[1][1] * J[2][2] - J[1][2] * J[2][1])
        - J[0][1] * (J[1][0] * J[2][2] - J[1][2] * J[2][0])
        + J[0][2] * (J[1][0] * J[2][1] - J[1][1] * J[2][0])
    )

def check_nondeg(net, w):
    y = [F(s) for s in w["y"]]
    k = [F(s) for s in w["k"]]
    u = [F(s) for s in w["u"]]
    d = [F(s) for s in w["d"]]
    x = [F(1), F(1), F(1)]
    if any(v <= 0 for v in y + k + u + d) or y == x:
        return False
    for z in (x, y):
        for i in range(3):
            if u[i] - d[i] * z[i] + sum(kr * mono(z, RX[r][0]) * DL[r][i] for kr, r in zip(k, net)) != 0:
                return False
        J = [
            [(-d[i] if i == j else F(0)) + sum(kr * dmono(z, RX[r][0], j) * DL[r][i] for kr, r in zip(k, net)) for j in range(3)]
            for i in range(3)
        ]
        if det3(J) == 0:
            return False
    return True

nd_ok = 0
nd_fail = []
for a in atoms:
    w = nd_map.get(a["id"], a["testigo"])
    if check_nondeg(a["r"], w):
        nd_ok += 1
    else:
        nd_fail.append(a["id"])
print(f"[CHECK] Nondegenerate witnesses (exact Fractions): {nd_ok}/1292 ok, fail={nd_fail}")

# 2. Independent MILP for max directed reactions without atoms (out of 84)
rows, cols, vals = [], [], []
ri = 0
seen_m = set()
for a in atoms:
    for p in P_RX:
        im = tuple(sorted(p[r] for r in a["r"]))
        if im in seen_m:
            continue
        seen_m.add(im)
        for r in im:
            rows.append(ri); cols.append(r); vals.append(1.0)
        ri += 1
# Constraint: sum_{r in im} x_r <= |im| - 1
rhs = [len(im) - 1.0 for im in sorted(seen_m)]
# Rebuild matrix matching sorted(seen_m)
rows, cols, vals = [], [], []
for ri, im in enumerate(sorted(seen_m)):
    for r in im:
        rows.append(ri); cols.append(r); vals.append(1.0)
A = csc_matrix((vals, (rows, cols)), shape=(len(seen_m), 84))
lc = LinearConstraint(A, -np.inf, np.array(rhs))
res = milp(c=-np.ones(84), integrality=np.ones(84), bounds=Bounds(0, 1), constraints=lc)
print(f"[CHECK] MILP max directed reactions w/o atoms: status={res.status} ({res.message}), max={int(round(-res.fun)) if res.success else None}")

# 3. Independent MILP for max reversible pairs without atoms (out of 42)
rev_pairs = []
rseen = set()
for i, (s, d) in enumerate(RX):
    if i in rseen:
        continue
    j = RX_IDX[(d, s)]
    rev_pairs.append((i, j))
    rseen.add(i); rseen.add(j)
rev_map = {}
for pi, (i, j) in enumerate(rev_pairs):
    rev_map[i] = pi; rev_map[j] = pi

# Any reversible set containing an atom contains its pair-closure
rev_forbid = set()
for a in atoms:
    for p in P_RX:
        ps = tuple(sorted({rev_map[p[r]] for r in a["r"]}))
        rev_forbid.add(ps)
# Prune supersets for speed
rev_forbid_sorted = sorted(rev_forbid, key=len)
rev_min_forbid = []
for ps in rev_forbid_sorted:
    s = set(ps)
    if not any(set(q) <= s for q in rev_min_forbid):
        rev_min_forbid.append(ps)
rows, cols, vals, rhs = [], [], [], []
for ri, ps in enumerate(rev_min_forbid):
    for pi in ps:
        rows.append(ri); cols.append(pi); vals.append(1.0)
    rhs.append(len(ps) - 1.0)
A2 = csc_matrix((vals, (rows, cols)), shape=(len(rev_min_forbid), 42))
res2 = milp(c=-np.ones(42), integrality=np.ones(42), bounds=Bounds(0, 1), constraints=LinearConstraint(A2, -np.inf, np.array(rhs)))
print(f"[CHECK] MILP max reversible pairs w/o atoms: status={res2.status} ({res2.message}), max={int(round(-res2.fun)) if res2.success else None}")
print(f"  (distinct forbidden rev patterns: {len(rev_min_forbid)}, catalog rev_min: {len(rev_min)})")
