"""F3 plan: exact combinatorics (branching cover by the maximal sets) and which weights work for which maximal set."""
import json, sys, itertools
import numpy as np, sympy as sp
sys.path.insert(0, "scripts")
from f2b_rays import l, m
from f2b_coefs import A, B, D, E_, G, OPP
V = {"0": (0, 0), "A": (1, 0), "2A": (2, 0), "A+B": (1, 1), "B": (0, 1), "2B": (0, 2)}
PAIRS = [q.split("-") for q in "0-2A 0-A+B 0-2B A-2A A-A+B A-B A-2B 2A-A+B 2A-B 2A-2B A+B-B A+B-2B B-2B".split()]
DIRS = [(V[a], V[b]) for p in PAIRS for a, b in (p, p[::-1])]
P = lambda s: [tuple(V[c.strip()] for c in q.split("→")) for q in s.split(";")]
sw = lambda e: (e[0][::-1], e[1][::-1]); mask = lambda S: sum(1 << DIRS.index(e) for e in S)
d = json.load(open("catalog/f0_maximal.json"))
ATOMS = [P(s) for s in d["atoms"]]; MAX = [P(e["reactions"]) for e in d["maximal"]]
AT = sorted({mask(x) for a in ATOMS for x in (a, map(sw, a))}, key=lambda x: (bin(x).count("1"), x))
MX = sorted({mask(x) for a in MAX for x in (a, map(sw, a))})
nodes = 0
def cov(X):
    global nodes; nodes += 1
    if any(X & M == X for M in MX): return True
    a = next((a for a in AT if a & X == a), None)
    return a is not None and all(cov(X & ~(1 << i)) for i in range(26) if a >> i & 1)
I, O = sp.Integer(1), sp.Integer(0)
POOL = {"A": A, "B": B, "M": (m, m, I, I), "L": (l, l, I, I), "D": D, "E": E_, "G": G, "P": OPP[0][1], "Q": OPP[1][1]}
g = np.concatenate([1 + np.array([0, 1e-3, .05, .3, 1, 4, 30]), 1 / (1 + np.array([1e-3, .05, .3, 1, 4, 30]))])
LL, MM = (a.ravel() for a in np.meshgrid(g, g)); half = (LL > 1) | ((LL == 1) & (MM > 1)); LL, MM = LL[half], MM[half]
def good(rs, p):
    q = np.array([np.broadcast_to(np.asarray(sp.lambdify((l, m), x)(LL, MM), float), LL.shape) for x in p]); z = (LL, MM)
    v = [q[0]-q[2], q[1]-q[3], LL*q[2]-q[0], MM*q[3]-q[1]]; f = np.array(v)
    c = [sum((b[i]-a[i]) * (q[i] - q[2+i] * LL**a[0] * MM**a[1]) for i in (0, 1)) for a, b in rs]
    return (np.array(v + c) >= -1e-9).all(0) & (f > 1e-12).any(0)
REG = {"l>=m>=1": (LL >= MM) & (MM >= 1), "m>=l>=1": (MM >= LL) & (LL >= 1), "lm>=1>m": (MM < 1) & (LL*MM >= 1), "lm<1,m<1": (MM < 1) & (LL*MM < 1)}
if __name__ == "__main__":
    print("atoms", len(ATOMS), "with swap", len(AT), "maximal", len(MAX), "with swap", len(MX)); print("cover", cov((1 << 26) - 1), "nodes", nodes)
    wit = [e for e in json.load(open("catalog/f1_witnesses.json")) if e["kind"] == "atom"]; pass
    print("both coordinates differ:", [all(a != b for a, b in zip(e["witness"]["x"], e["witness"]["y"])) for e in wit])
    for i, rs in enumerate(MAX):
        gd = {n: good(rs, p) for n, p in POOL.items()}
        print(i + 1, len(rs), {r: "".join(n for n in POOL if gd[n][s].all()) or f"-- {np.any([v[s] for v in gd.values()], 0).mean():.2f}" for r, s in REG.items()})
