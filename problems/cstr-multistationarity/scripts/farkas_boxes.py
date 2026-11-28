"""Certify a hard sign case by piecewise-constant Farkas certificates.

Case p (sign of y_i - 1 for each species; here all nonzero). For fixed y the conditions on the
rate constants are C(y) k > 0 and k > 0 (rows documented in farkas_explore.py). If mu >= 0,
mu != 0 and mu^T C(y) <= 0 entrywise, then mu^T C(y) k <= 0 < mu^T C(y) k for any k > 0, a
contradiction: no k exists for that y (Motzkin transposition).

Change of variables y_i = z_i (p_i < 0) or y_i = 1/z_i (p_i > 0) maps the case to z in (0,1)^n;
C is multiplied by D = prod_{p_i > 0} z_i^2 > 0, which makes it polynomial and changes no sign.
The closed cube [0,1]^n is covered by boxes; on each box a rational mu (from an LP at the centre)
is fixed and Z3 checks that no z in the closed box has (mu^T C)_r > 0 for some r. A box that
fails is halved. If every box is certified, the case is impossible: at most one steady state
in this sign pattern. Usage: farkas_boxes.py <id> <time_budget_s>"""
import json, sys, time
from fractions import Fraction as F
import numpy as np
import sympy as sp
import z3
from scipy.optimize import linprog
sys.path.insert(0, "scripts")
import classify as C
from z3_split import patterns

def setup(net, pat):
    n = net["n"]; R = C.directed(net)
    Zs = sp.symbols(f"z0:{n}", positive=True)
    Y = [Zs[i] if p < 0 else 1 / Zs[i] for i, p in enumerate(pat)]
    D = sp.Mul(*[Zs[i] ** 2 for i, p in enumerate(pat) if p > 0])
    rows = []
    for i, p in enumerate(pat):
        S = [C.counts(b, n)[i] - C.counts(a, n)[i] for a, b in R]
        mono = [sp.Mul(*[Y[j] ** C.counts(a, n)[j] for j in range(n)]) for a, b in R]
        rows.append([sp.expand(sp.cancel(D * p * S[r] * (mono[r] - 1))) for r in range(len(R))])
        rows.append([sp.expand(sp.cancel(D * p * S[r] * (mono[r] - Y[i]))) for r in range(len(R))])
    num = sp.lambdify(Zs, sp.Matrix(rows), "numpy")
    return Zs, rows, num

def certify(net, pat, budget):
    n = net["n"]; Zs, rows, num = setup(net, pat)
    m, ncol = len(rows), len(rows[0])
    zv = [z3.Real(f"z{i}") for i in range(n)]
    env = {f"z{i}": zv[i] for i in range(n)}
    rowz = [[eval(str(e).replace("^", "**"), {}, env) if e != 0 else z3.RealVal(0) for e in row] for row in rows]
    stack = [([F(0)] * n, [F(1)] * n, 0)]; done = []; t0 = time.time(); maxdepth = 0
    while stack:
        if time.time() - t0 > budget: return "timeout", len(done), len(stack), maxdepth
        lo, hi, depth = stack.pop(); maxdepth = max(maxdepth, depth)
        c = [float((a + b) / 2) for a, b in zip(lo, hi)]
        A = np.array(num(*c), dtype=float)
        # minimise t subject to mu^T A[:, r] <= t, sum mu = 1, mu >= 0
        res = linprog(np.r_[np.zeros(m), 1.0], A_ub=np.c_[A.T, -np.ones(ncol)], b_ub=np.zeros(ncol),
                      A_eq=np.r_[np.ones(m), 0.0][None, :], b_eq=[1], bounds=[(0, None)] * m + [(None, None)], method="highs")
        ok = False
        if res.status == 0 and res.x[-1] <= 1e-12:
            mu = [F(v).limit_denominator(10 ** 4) if v > 1e-12 else F(0) for v in res.x[:m]]
            if any(mu):
                s = z3.Solver(); s.set("timeout", 20000)
                s.add(*[zv[i] >= z3.RealVal(str(lo[i])) for i in range(n)], *[zv[i] <= z3.RealVal(str(hi[i])) for i in range(n)])
                s.add(z3.Or(*[sum(z3.RealVal(str(mu[j])) * rowz[j][r] for j in range(m) if mu[j]) > 0 for r in range(ncol)]))
                if s.check() == z3.unsat:
                    done.append({"lo": [str(t) for t in lo], "hi": [str(t) for t in hi], "mu": [str(t) for t in mu]}); ok = True
        if not ok:
            if depth >= 40: return "stuck", len(done), len(stack), maxdepth
            k = max(range(n), key=lambda i: hi[i] - lo[i]); mid = (lo[k] + hi[k]) / 2
            for a, b in ((lo[k], mid), (mid, hi[k])):
                l2, h2 = list(lo), list(hi); l2[k], h2[k] = a, b; stack.append((l2, h2, depth + 1))
    return "certified", done, 0, maxdepth

if __name__ == "__main__":
    nets = {str(e["id"]): e for e in json.load(open("catalog/classification_r3_n3.json"))}
    z = json.load(open("catalog/z3_r3_n3.json"))
    i, budget = sys.argv[1], float(sys.argv[2])
    hard = [p for p, v in zip(patterns(3), z[i]["cases"]) if v != "unsat"]
    out = {}
    for pat in hard:
        t = time.time(); r, boxes, left, md = certify(nets[i], pat, budget)
        print(i, pat, r, "boxes", boxes if isinstance(boxes, int) else len(boxes), "left", left, "depth", md, f"{time.time()-t:.0f}s", flush=True)
        out[str(pat)] = {"result": r, "boxes": boxes if r == "certified" else None}
    try: allc = json.load(open("catalog/farkas_certificates.json"))
    except FileNotFoundError: allc = {}
    allc[i] = out; json.dump(allc, open("catalog/farkas_certificates.json", "w"), indent=1)
