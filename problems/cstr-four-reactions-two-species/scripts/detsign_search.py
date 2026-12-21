"""Witness search guided by the sign of det(-J) on the undecided three-reaction networks.

1. Sample a positive point x and rate constants k, outflows d (log-uniform, wide range); the inflows
   u = d*x - S r(k, x) are then forced, and the sample is kept if u > 0 (x is a steady state).
2. If det(-J)(x) < 0, x is a saddle-type steady state: look for other positive steady states
   with the same parameters (Newton from many starts).
3. Round the two steady states to rationals and run the exact witness step of classify.py
   (exact nullspace over Q, positive rate constants), which re-checks everything exactly.
Output: catalog/detsign_<src>.json with the new witnesses and, for each network, whether a
negative det(-J) was ever seen."""
import json, sys, random
import numpy as np
from fractions import Fraction as F
from scipy.optimize import fsolve
import sympy as sp
sys.path.insert(0, "scripts")
import classify as C
from scipy.optimize import linprog

def setup(net):
    n = net["n"]; R = C.directed(net)
    A = np.array([C.counts(a, n) for a, b in R], float)
    S = np.array([np.array(C.counts(b, n)) - np.array(C.counts(a, n)) for a, b in R], float)
    return n, R, A, S

def rhs(x, k, u, d, A, S):
    r = k * np.prod(x[None, :] ** A, axis=1)
    return u - d * x + S.T @ r

def negdetJ(x, k, d, A, S):
    r = k * np.prod(x[None, :] ** A, axis=1)
    J = -np.diag(d) + S.T @ (r[:, None] * A / x[None, :])
    return np.linalg.det(-J)

def exact_at(net, x, y):
    """classify.find_witness restricted to the given pair of points."""
    n = net["n"]; m = len(C.directed(net)) + 2 * n
    Arows = C.theta_rows(net, x) + C.theta_rows(net, y)
    Af = np.array([[float(v) for v in row] for row in Arows])
    res = linprog(np.zeros(m), A_eq=Af, b_eq=np.zeros(len(Arows)), bounds=[(1, 1e6)] * m, method="highs")
    if res.status != 0: return None
    N = sp.Matrix([[sp.Rational(v.numerator, v.denominator) for v in row] for row in Arows]).nullspace()
    if not N: return None
    B = np.array([[float(v) for v in vec] for vec in N]).T
    c, *_ = np.linalg.lstsq(B, res.x, rcond=None)
    for den in (1, 2, 4, 8, 16, 64, 256, 1024):
        cq = [sp.Rational(round(ci * den), den) for ci in c]
        th = sum((cq[j] * N[j] for j in range(len(N))), sp.zeros(m, 1))
        if all(t > 0 for t in th):
            theta = [F(int(t.p), int(t.q)) for t in th]
            assert all(v == 0 for v in C.f_exact(net, theta, x)) and all(v == 0 for v in C.f_exact(net, theta, y))
            dx, dy = C.jac_det_exact(net, theta, x), C.jac_det_exact(net, theta, y)
            if dx != 0 and dy != 0:
                return {"x": [str(v) for v in x], "y": [str(v) for v in y], "theta": [str(v) for v in theta],
                        "detJx": str(dx), "detJy": str(dy), "method": "detsign"}
    return None

def rat(v):
    return [F(round(t * 64)) / 64 if t > 0.5 else F(max(1, round(t * 4096)), 4096) for t in v]

def search(net, rng, samples=3000):
    n, R, A, S = setup(net)
    seen_neg = False
    for _ in range(samples):
        x = np.exp(rng.uniform(-3, 3, n)); k = np.exp(rng.uniform(-4, 4, len(R))); d = np.exp(rng.uniform(-3, 3, n))
        u = d * x - S.T @ (k * np.prod(x[None, :] ** A, axis=1))
        if np.any(u <= 0) or negdetJ(x, k, d, A, S) >= 0: continue
        seen_neg = True
        for _ in range(60):
            z0 = np.exp(rng.uniform(-4, 4, n))
            sol, info, ier, _m = fsolve(lambda z: rhs(np.abs(z), k, u, d, A, S), z0, full_output=True)
            y = np.abs(sol)
            if ier == 1 and np.all(y > 1e-6) and np.max(np.abs(rhs(y, k, u, d, A, S))) < 1e-9 and np.max(np.abs(np.log(y / x))) > 1e-2:
                w = exact_at(net, rat(x), rat(y))
                if w: return w, True
        # one negative point is enough to try; keep sampling for other negative points
    return None, seen_neg

if __name__ == "__main__":
    src = sys.argv[1]; budget = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    nets = json.load(open(src)); rng = np.random.default_rng(7)
    out = {}; found = neg = 0
    und = [e for e in nets if e["status"] == "undecided"]
    for i, e in enumerate(und):
        w, s = search(e, rng, budget)
        neg += s
        if w: found += 1
        out[e["id"]] = {"witness": w, "negative_det_seen": s}
        if i % 25 == 0: print(i, len(und), "found", found, "neg", neg, flush=True)
    json.dump(out, open(src.replace(".json", "_detsign.json"), "w"), indent=1)
    print("final: undecided", len(und), "new witnesses", found, "negative det seen", neg)
