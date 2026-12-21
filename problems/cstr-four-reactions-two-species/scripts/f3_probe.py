"""Numerical look ahead for F3 (NOT a proof): do weights of the two-tank argument exist for the 20 maximal directed sets
without an atom?  For 600 sampled ratios (l, m) of each set, a linear program looks for the best weights."""
import json, sys, numpy as np
sys.path.insert(0, "scripts")
from scipy.optimize import linprog
from f2b_rays import region_samples
V = {"0": (0, 0), "A": (1, 0), "2A": (2, 0), "A+B": (1, 1), "B": (0, 1), "2B": (0, 2)}
def ok(rs, l, m):
    z = (l, m); R = []
    for i in (0, 1):
        e = np.zeros(4); e[i] = 1; e[2+i] = -1; R.append(e); e = np.zeros(4); e[i] = -1; e[2+i] = z[i]; R.append(e)
    n = [np.abs(r).max() for r in R]
    for a, b in rs:
        s = (b[0]-a[0], b[1]-a[1]); w = l**a[0] * m**a[1]; R.append(np.array([s[0], s[1], -w*s[0], -w*s[1]]))
    A = np.array([r / np.abs(r).max() for r in R]); r = linprog(-A[:4].sum(0), A_ub=-A, b_ub=np.zeros(len(A)), bounds=[(-1, 1)]*4, method="highs")
    return -r.fun
sets = [[tuple(V[c.strip()] for c in q.split("→")) for q in e["reactions"].split(";")] for e in json.load(open("catalog/f0_maximal.json"))["maximal"]]
for i, rs in enumerate(sets):
    v = [(ok(rs, L, M), k, round(float(L), 3), round(float(M), 3)) for k, (a, b) in region_samples(1, 120).items() for L, M in zip(a, b) if max(abs(np.log(L)), abs(np.log(M))) > .01]
    print(i + 1, len(rs), "points", len(v), "min", min(v)[:2], "without weights", sum(x[0] < 1e-9 for x in v), flush=True)
