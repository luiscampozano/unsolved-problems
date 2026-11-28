"""Dense scan for the open networks: for fixed y the steady-state conditions are linear in
theta = (k, u, d), so 'is there a positive theta making x = (1,1,1) and y both steady states?' is an
LP. Scan y log-uniformly inside the undecided sign pattern; any feasible y gives an exact witness
(detsign_search.exact_at). No hit is evidence, not proof."""
import json, sys, time
import numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
sys.path.insert(0, "scripts")
import classify as C, detsign_search as D
from z3_split import patterns
def rows(net, y):
    n = net["n"]; R = C.directed(net)
    A = []
    for pt in ([1.0] * n, y):
        for i in range(n):
            row = []
            for a, b in R:
                row.append((C.counts(b, n)[i] - C.counts(a, n)[i]) * np.prod([pt[j] ** C.counts(a, n)[j] for j in range(n)]))
            row += [1.0 if j == i else 0.0 for j in range(n)] + [-pt[i] if j == i else 0.0 for j in range(n)]
            A.append(row)
    return np.array(A)
nets = {str(e["id"]): e for e in json.load(open("catalog/classification_r3_n3.json"))}
z = json.load(open("catalog/z3_r3_n3.json"))
rng = np.random.default_rng(11); budget = float(sys.argv[1]); out = {}
for i in sys.argv[2:]:
    net = nets[i]; pats = [p for p, v in zip(patterns(3), z[i]["cases"]) if v != "unsat"]
    t = time.time(); tried = 0; hit = None
    m = len(C.directed(net)) + 6
    while time.time() - t < budget and not hit:
        p = pats[tried % len(pats)]
        y = [1.0 if s == 0 else float(np.exp(-rng.uniform(0, 7) if s < 0 else rng.uniform(0, 7))) for s in p]
        res = linprog(np.zeros(m), A_eq=rows(net, y), b_eq=np.zeros(6), bounds=[(1, 1e9)] * m, method="highs")
        tried += 1
        if res.status == 0:
            yq = [F(v).limit_denominator(10 ** 6) for v in y]
            w = D.exact_at(net, [F(1)] * 3, yq)
            if w: hit = w
    out[i] = {"tried": tried, "witness": hit}
    print(i, "patterns", pats, "LPs", tried, "HIT" if hit else "none", flush=True)
json.dump(out, open("catalog/lp_scan_open.json", "w"), indent=1)
