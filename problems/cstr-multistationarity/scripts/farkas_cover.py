"""Rigorous certificate for a hard sign case p (all p_i != 0) by piecewise-constant Farkas
multipliers, verified by Z3 on polynomial problems in at most 3 variables (no rate constants).

Region of the case: y_i < 1 (p_i < 0) or y_i > 1 (p_i > 0). Covered by two parts:
FAR:  z-coordinates y_i = z_i (p_i < 0) or 1/z_i (p_i > 0), z in [0,1]^n, rows scaled by
      prod_{p_i>0} z_i^2 > 0; boxes inside the corner [3/4,1]^n are skipped (handled by NEAR).
NEAR: the corner corresponds to y_i - 1 in [-1/4, 0] or [0, 1/3]; write y = 1 + eps*v with
      |v|_inf = 1 (face k: v_k = p_k, other v_j in [0,1]*p_j) and eps in [0, 1/3]; rows are
      divided by eps > 0 (exact polynomial division). This covers a superset of the corner.
Rows (for k > 0 these must all be positive; see farkas_explore.py):
  p_i * sum_r S_ir k_r (y^a_r - 1),   p_i * sum_r S_ir k_r (y^a_r - y_i).
A box is certified when a rational mu >= 0, mu != 0 satisfies mu^T rows <= 0 on the whole
closed box (Z3 unsat of the negation). Then no k > 0 exists for any y in the box."""
import json, sys, time
from fractions import Fraction as F
import numpy as np
import sympy as sp
import z3
from scipy.optimize import linprog
sys.path.insert(0, "scripts")
import classify as C
from z3_split import patterns

def raw_rows(net, pat, Y):
    n = net["n"]; R = C.directed(net); rows = []
    for i, p in enumerate(pat):
        S = [C.counts(b, n)[i] - C.counts(a, n)[i] for a, b in R]
        mono = [sp.Mul(*[Y[j] ** C.counts(a, n)[j] for j in range(n)]) for a, b in R]
        rows.append([p * S[r] * (mono[r] - 1) for r in range(len(R))])
        rows.append([p * S[r] * (mono[r] - Y[i]) for r in range(len(R))])
    return rows

def cover(rows, V, lo0, hi0, skip, budget, t0, fallback=None):
    m, ncol = len(rows), len(rows[0]); nv = len(V)
    num = sp.lambdify(V, sp.Matrix(rows), "numpy")
    zv = [z3.Real(str(v)) for v in V]; env = {str(v): zv[i] for i, v in enumerate(V)}
    rz = [[eval(str(e), {}, env) if e != 0 else z3.RealVal(0) for e in row] for row in rows]
    stack = [(list(lo0), list(hi0), 0)]; boxes = []
    while stack:
        if time.time() - t0 > budget: return None, len(boxes), len(stack)
        lo, hi, depth = stack.pop()
        if skip(lo, hi): continue
        c = [float((a + b) / 2) for a, b in zip(lo, hi)]
        A = np.array(num(*c), dtype=float).reshape(m, ncol)
        res = linprog(np.r_[np.zeros(m), 1.0], A_ub=np.c_[A.T, -np.ones(ncol)], b_ub=np.zeros(ncol),
                      A_eq=np.r_[np.ones(m), 0.0][None, :], b_eq=[1], bounds=[(0, None)] * m + [(None, None)], method="highs")
        ok = False
        if res.status == 0 and res.x[-1] <= 1e-12:
            mu = [F(v).limit_denominator(10 ** 4) if v > 1e-9 else F(0) for v in res.x[:m]]
            if any(mu):
                s = z3.Solver(); s.set("timeout", 20000)
                s.add(*[zv[i] >= z3.RealVal(str(lo[i])) for i in range(nv)], *[zv[i] <= z3.RealVal(str(hi[i])) for i in range(nv)])
                s.add(z3.Or(*[sum(z3.RealVal(str(mu[j])) * rz[j][r] for j in range(m) if mu[j]) > 0 for r in range(ncol)]))
                if s.check() == z3.unsat:
                    boxes.append({"lo": [str(t) for t in lo], "hi": [str(t) for t in hi], "mu": [str(t) for t in mu]}); ok = True
        if not ok and fallback is not None and depth >= 9:
            if fallback(lo, hi):
                boxes.append({"lo": [str(t) for t in lo], "hi": [str(t) for t in hi], "z3": "unsat"}); ok = True
        if not ok:
            if depth >= 30:
                print("stuck box", [str(t) for t in lo], [str(t) for t in hi], flush=True)
                return None, len(boxes), -1
            k = max(range(nv), key=lambda i: hi[i] - lo[i]); mid = (lo[k] + hi[k]) / 2
            for a, b in ((lo[k], mid), (mid, hi[k])):
                l2, h2 = list(lo), list(hi); l2[k], h2[k] = a, b; stack.append((l2, h2, depth + 1))
    return boxes, len(boxes), 0

def make_fallback(net, pat, T, f, V, Ysym):
    """Full Z3 query (y and k, auxiliary-variable encoding) restricted to one chart box."""
    n = net["n"]; R = C.directed(net)
    def fb(lo, hi):
        cv = {str(v): z3.Real("c_" + str(v)) for v in V}
        yv = [z3.Real(f"y{i}") for i in range(n)]; kv = [z3.Real(f"k{r}") for r in range(len(R))]
        cons = [cv[str(v)] >= z3.RealVal(str(a)) for v, a in zip(V, lo)] + [cv[str(v)] <= z3.RealVal(str(b)) for v, b in zip(V, hi)]
        for i in range(n):
            e = Ysym[i]
            if e.is_Pow or (e.is_Atom and str(e).startswith("z") and pat[i] > 0 and False):
                pass
            num, den = sp.fraction(sp.together(e))
            cons.append(yv[i] * eval(str(den), {}, cv) == eval(str(num), {}, cv))
        cons += [y > 0 for y in yv] + [k > 0 for k in kv] + [kv[0] == 1]
        for i in range(n):
            S = [C.counts(b, n)[i] - C.counts(a, n)[i] for a, b in R]
            mono = []
            for a, b in R:
                t = z3.RealVal(1)
                for j in range(n):
                    for _ in range(C.counts(a, n)[j]): t = t * yv[j]
                mono.append(t)
            Ni = sum((S[r] * kv[r] * (mono[r] - 1) for r in range(len(R)) if S[r]), z3.RealVal(0))
            Ui = sum((S[r] * kv[r] * (mono[r] - yv[i]) for r in range(len(R)) if S[r]), z3.RealVal(0))
            cons += [pat[i] * Ni > 0, pat[i] * Ui > 0]
        s = z3.SolverFor("QF_NRA"); s.set("timeout", 30000); s.add(*cons)
        return s.check() == z3.unsat
    return fb

def strip_rho(rows, rho):
    """Divide each column, then each row, by the largest power of rho dividing it (column
    scaling = rescaling k_r > 0, row scaling = rescaling a strict inequality by rho^j > 0)."""
    rows = [list(r) for r in rows]
    def power(es):
        nz = [e for e in es if e != 0]
        if not nz: return 0
        return min(min(m[0] for m in sp.Poly(e, rho).monoms()) for e in nz)
    for c in range(len(rows[0])):
        k = power([r[c] for r in rows])
        if k: 
            for r in rows: r[c] = sp.expand(sp.cancel(r[c] / rho ** k))
    for r in rows:
        k = power(r)
        if k: r[:] = [sp.expand(sp.cancel(e / rho ** k)) for e in r]
    return rows

def certify(net, pat, budget):
    """Charts: T = coordinates with z_i in [3/4, 1] (y close to 1). For T empty, z in [0, 3/4]^n.
    For T nonempty: y_i - 1 = rho*v_i (i in T), max |v_i| = 1 attained at a face coordinate f,
    rho in [0, 1/3]; other coordinates z_i in [0, 3/4]. The charts cover the whole case."""
    import itertools
    n = net["n"]; t0 = time.time(); cert = {}
    rho = sp.Symbol("rho"); Zs = sp.symbols(f"z0:{n}"); vs = sp.symbols(f"v0:{n}")
    for size in range(0, n + 1):
        for T in itertools.combinations(range(n), size):
            faces = T if T else (None,)
            for f in faces:
                Y = []; V = []; lo = []; hi = []
                D = sp.Integer(1)
                for i in range(n):
                    if i in T:
                        vi = sp.Integer(pat[i]) if i == f else vs[i]
                        Y.append(1 + rho * vi)
                        if i != f:
                            V.append(vs[i]); lo.append(F(0) if pat[i] > 0 else F(-1)); hi.append(F(1) if pat[i] > 0 else F(0))
                    else:
                        Y.append(Zs[i] if pat[i] < 0 else 1 / Zs[i])
                        if pat[i] > 0: D *= Zs[i] ** 2
                        V.append(Zs[i]); lo.append(F(0)); hi.append(F(3, 4))
                if T: V = [rho] + V; lo = [F(0)] + lo; hi = [F(1, 3)] + hi
                rows = [[sp.expand(sp.cancel(D * e)) for e in row] for row in raw_rows(net, pat, Y)]
                if T: rows = strip_rho(rows, rho)
                fb = make_fallback(net, pat, T, f, V, Y)
                b, nb, st = cover(rows, V, lo, hi, lambda lo, hi: False, budget, t0, fb)
                key = f"T={T},face={f}"
                if b is None: return f"{key}: " + ("stuck" if st == -1 else "timeout"), nb
                cert[key] = b
    return "certified", cert

if __name__ == "__main__":
    nets = {str(e["id"]): e for e in json.load(open("catalog/classification_r3_n3.json"))}
    z = json.load(open("catalog/z3_r3_n3.json"))
    i, budget = sys.argv[1], float(sys.argv[2])
    hard = [p for p, v in zip(patterns(3), z[i]["cases"]) if v != "unsat"]
    try: allc = json.load(open("catalog/farkas_certificates.json"))
    except FileNotFoundError: allc = {}
    allc[i] = {}
    for pat in hard:
        t = time.time(); r, info = certify(nets[i], pat, budget)
        nbox = sum(len(v) for v in info.values()) if r == "certified" else info
        print(i, pat, r, "boxes", nbox, f"{time.time()-t:.0f}s", flush=True)
        allc[i][str(pat)] = {"result": r, "certificate": info if r == "certified" else None}
    json.dump(allc, open("catalog/farkas_certificates.json", "w"), indent=1)
