"""Phase 6. How many networks are bistable, by number of reactions, up to A<->B (counted with the classification; not in Lean).
Also how many contain one of the 16 atoms of multistationarity.  Needs numpy.  Run from scripts/."""
import json
from math import comb
import numpy as np
from crn import *
U = [i for i in range(N) if DIRS[i][0] != (0, 0)]; P = {r: j for j, r in enumerate(U)}; n = len(U)
S = np.arange(1 << n, dtype=np.uint32); size = np.bitwise_count(S).astype(np.int64)
im = np.zeros_like(S)
for j, r in enumerate(U): im |= ((S >> j) & 1) << P[swset([r])[0]]
def has(sets):
    o = np.zeros(1 << n, bool)
    for s in sets:
        for t in {tuple(sorted(s)), tuple(sorted(swset(s)))}:
            m = np.uint32(sum(1 << P[i] for i in t)); o |= (S & m) == m
    return o
bi = has([m["set"] for m in json.load(open("../catalog/minimal.json"))])
at = has([[IDX[(tuple(a), tuple(b))] for a, b in r] for r in json.load(open("../catalog/atoms16.json"))])
assert not (bi & ~at).any()
def table(mask):
    """Orbits under A<->B by size, with the reactions 0->2A, 0->A+B, 0->2B (they never matter) put back: Burnside."""
    c = np.bincount(size[mask], minlength=n + 1); f = np.bincount(size[mask & (im == S)], minlength=n + 1); out = [0] * (N + 1)
    for m in range(n + 1):
        for z in range(4): out[m + z] += int(c[m]) * comb(3, z)
        for z, k in ((0, 1), (1, 1), (2, 1), (3, 1)): out[m + z] += int(f[m]) * k   # fixed sets of the three: {}, {A+B}, {2A,2B}, all
    assert all(v % 2 == 0 for v in out); return [v // 2 for v in out]
al, mu, b = table(np.ones(1 << n, bool)), table(at), table(bi)
print("size | networks | multistationary | bistable")
for m in range(N + 1): print(m, al[m], mu[m], b[m])
print("total", sum(al), sum(mu), sum(b)); json.dump(dict(networks=al, multistationary=mu, bistable=b), open("../catalog/counts.json", "w"))
