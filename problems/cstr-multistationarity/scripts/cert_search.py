"""Product (Handelman-type) certificates of infeasibility for one sign case.

Case (z3_unique3 encoding, x = (1,...,1), k_0 = 1 not imposed: homogeneous): strict polynomial
inequalities g_j > 0: y_i > 0, k_r > 0, p_i (y_i - 1) > 0, p_i N_i > 0, p_i U_i > 0, and for p_i = 0
the equalities y_i = 1 (substituted) and N_i = 0 (multiplied by monomials, free coefficients).
Certificate: rational c_alpha >= 0, not all 0, with  sum_alpha c_alpha prod_j g_j^alpha_j
+ sum_m e_m * m * N_i == 0  identically. Every product is > 0, so the case is impossible.
The LP is solved in floating point, then an exact rational certificate is recovered on the
support (exact nullspace) and checked by exact polynomial arithmetic."""
import itertools, json, sys
from fractions import Fraction as F
import numpy as np
import sympy as sp
from scipy.optimize import linprog
sys.path.insert(0, "scripts")
import classify as C

def case_polys(net, pat):
    n = net["n"]; R = C.directed(net)
    Y = sp.symbols(f"y0:{n}", positive=True); K = sp.symbols(f"k0:{len(R)}", positive=True)
    Yv = [1 if p == 0 else Y[i] for i, p in enumerate(pat)]
    g = [Y[i] for i in range(n) if pat[i] != 0] + list(K)
    eqs = []
    for i, p in enumerate(pat):
        S = [C.counts(b, n)[i] - C.counts(a, n)[i] for a, b in R]
        mono = [sp.Mul(*[Yv[j] ** C.counts(a, n)[j] for j in range(n)]) for a, b in R]
        Ni = sp.expand(sum(S[r] * K[r] * (mono[r] - 1) for r in range(len(R))))
        Ui = sp.expand(sum(S[r] * K[r] * (mono[r] - Yv[i]) for r in range(len(R))))
        if p == 0: eqs.append(Ni)
        else: g += [sp.expand(p * (Y[i] - 1)), sp.expand(p * Ni), sp.expand(p * Ui)]
    vars_ = [Y[i] for i in range(n) if pat[i] != 0] + list(K)
    return vars_, g, eqs

def search(vars_, g, eqs, deg=2, eqdeg=1):
    prods = []
    for d in range(1, deg + 1):
        for comb in itertools.combinations_with_replacement(range(len(g)), d):
            prods.append(comb)
    terms = [sp.Poly(sp.expand(sp.Mul(*[g[j] for j in comb])), *vars_) for comb in prods]
    monos = [sp.Mul(*m) for d in range(0, eqdeg + 1) for m in itertools.combinations_with_replacement(vars_, d)]
    eterms = [sp.Poly(sp.expand(e * m), *vars_) for e in eqs for m in monos]
    allm = sorted({mm for t in terms + eterms for mm in t.as_dict()})
    idx = {m: i for i, m in enumerate(allm)}
    A = np.zeros((len(allm), len(terms) + len(eterms)))
    for j, t in enumerate(terms + eterms):
        for m, c in t.as_dict().items(): A[idx[m], j] = float(c)
    nt, ne = len(terms), len(eterms)
    res = linprog(np.zeros(nt + ne), A_eq=np.r_[A, np.r_[np.ones(nt), np.zeros(ne)][None, :]], b_eq=np.r_[np.zeros(len(allm)), 1.0],
                  bounds=[(0, None)] * nt + [(None, None)] * ne, method="highs")
    if res.status != 0: return None
    supp = [j for j in range(nt) if res.x[j] > 1e-9]
    esupp = list(range(nt, nt + ne))
    # exact: nullspace of A restricted to support, find a combination close to the LP point
    cols = supp + esupp
    M = sp.Matrix([[sp.Rational(int(A[r, c])) if A[r, c] == int(A[r, c]) else sp.nsimplify(A[r, c]) for c in cols] for r in range(len(allm))])
    N = M.nullspace()
    if not N: return None
    B = np.array([[float(v) for v in vec] for vec in N]).T
    target = res.x[cols]
    coef, *_ = np.linalg.lstsq(B, target, rcond=None)
    for den in (1, 2, 4, 8, 16, 64, 256, 1024, 4096):
        cq = [sp.Rational(round(c * den), den) for c in coef]
        sol = sum((cq[j] * N[j] for j in range(len(N))), sp.zeros(len(cols), 1))
        if all(sol[i] >= 0 for i in range(len(supp))) and any(sol[i] > 0 for i in range(len(supp))):
            cert = {"products": [[list(prods[supp[i]]), str(sol[i])] for i in range(len(supp)) if sol[i] != 0],
                    "eq_multipliers": [[(cols[i] - nt), str(sol[i])] for i in range(len(supp), len(cols)) if sol[i] != 0]}
            # exact check
            total = sum(sp.Rational(c) * sp.Mul(*[g[j] for j in comb]) for comb, c in cert["products"])
            total += sum(sp.Rational(c) * (eqs[(k) // len(monos)] * monos[k % len(monos)]) for k, c in cert["eq_multipliers"])
            if sp.expand(total) == 0: return cert
    return None

if __name__ == "__main__":
    from z3_split import patterns
    src = sys.argv[1]; deg = int(sys.argv[2])
    nets = [e for e in json.load(open(src)) if e["status"] == "undecided"]
    ok = tot = 0; fails = []
    for e in nets:
        allp = True
        for pat in patterns(e["n"]):
            vars_, g, eqs = case_polys(e, pat)
            cert = search(vars_, g, eqs, deg)
            tot += 1; ok += cert is not None
            if cert is None: allp = False; fails.append((e["id"], pat))
        print(e["id"], "all cases certified" if allp else "some case missing", flush=True)
    print("cases certified", ok, "of", tot)
