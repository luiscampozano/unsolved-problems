"""Pick the constraints g >= 0 (from a chain's NG list) that actually cut the region, by sampling.
Used only to make the LP smaller; a certificate that uses fewer true hypotheses is still valid."""
import os, random
import sympy as sp

def prune(NG, Y, pat=None, n=60000, seed=1):
    fn = [sp.lambdify(Y, g) for g in NG]; rnd = random.Random(seed)
    pat = pat or tuple(int(x) for x in os.environ.get("PAT", "0,0,0").split(","))
    def draw():
        p = []
        for s in pat:
            if s < 0: p.append(rnd.uniform(0, 1))
            elif s > 0: p.append(10 ** rnd.uniform(0, 2))
            else: p.append(10 ** rnd.uniform(-2, 2))
        return p
    pts = [draw() for _ in range(n)]
    vals = [[f(*p) >= -1e-12 for f in fn] for p in pts]
    S = list(range(len(NG)))
    changed = True
    while changed:
        changed = False
        base = sum(1 for v in vals if all(v[j] for j in S))
        for i in sorted(S, key=lambda i: -sum(1 for v in vals if not v[i])):
            rest = [j for j in S if j != i]
            if sum(1 for v in vals if all(v[j] for j in rest)) == base:
                S = rest; changed = True; break
    k = int(os.environ.get("PRUNEK", "0"))
    if k:  # add back the k constraints that cut the most sample points on their own
        extra = sorted((i for i in range(len(NG)) if i not in S), key=lambda i: -sum(1 for v in vals if not v[i]))[:k]
        S = sorted(S + extra)
    return S
