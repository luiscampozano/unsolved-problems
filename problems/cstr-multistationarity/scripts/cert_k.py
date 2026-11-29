"""Farkas certificates with polynomial multipliers in y, for one sign case (z3_unique3 encoding).

Rows (each > 0): p_i N_i, p_i U_i (linear in k), and the constants k_r > 0. Multipliers: products
m(y) of the generators y_i (p_i != 0) and p_i (y_i - 1) (positive), and squares (y^a - y^b)^2 of
the reversible pairs (nonnegative), up to a degree D. A product containing a square is >= 0, not
> 0, so the contradiction needs some row term whose multiplier is a product of positive generators
only (checked). A certificate is
  sum_{rows j, m} c_{j,m} m(y) row_j(y,k) + sum_{r, m} e_{r,m} m(y) k_r + sum_{eq i, m} f_{i,m} m(y) N_i == 0
identically, with c, e >= 0 rational, not all c zero, f free (equalities N_i = 0 when p_i = 0).
Every term with c or e is > 0 and the f-terms are 0, so the case is impossible.
LP in floating point, exact rational reconstruction on the support, exact identity check."""
import itertools, json, sys, time
import numpy as np
import sympy as sp
from scipy.optimize import linprog
sys.path.insert(0, "scripts")
import classify as C
import os
SQUARES = os.environ.get('SQUARES', '0') == '1'   # off: soundness needs a strictly positive row term

def case(net, pat):
    n = net["n"]; R = C.directed(net)
    Y = sp.symbols(f"y0:{n}", positive=True); K = sp.symbols(f"k0:{len(R)}", positive=True)
    Yv = [1 if p == 0 else Y[i] for i, p in enumerate(pat)]
    rows, eqs, gens = [], [], []
    for i, p in enumerate(pat):
        S = [C.counts(b, n)[i] - C.counts(a, n)[i] for a, b in R]
        mono = [sp.Mul(*[Yv[j] ** C.counts(a, n)[j] for j in range(n)]) for a, b in R]
        Ni = sp.expand(sum(S[r] * K[r] * (mono[r] - 1) for r in range(len(R))))
        Ui = sp.expand(sum(S[r] * K[r] * (mono[r] - Yv[i]) for r in range(len(R))))
        if p == 0: eqs.append(Ni)
        else:
            rows += [sp.expand(p * Ni), sp.expand(p * Ui)]
            gens += [Y[i], sp.expand(p * (Y[i] - 1))]
    yv = [Y[i] for i in range(n) if pat[i] != 0]
    if SQUARES:
        # squares of the equilibrium differences of each reversible pair: >= 0, may vanish inside
        # the region (on the pair's equilibrium curve), which products of positive generators cannot
        for j in range(0, len(R) - 1, 2):
            a, b = R[j]
            if R[j + 1] != (b, a): continue
            dlt = sp.expand(sp.Mul(*[Yv[t] ** C.counts(a, n)[t] for t in range(n)]) - sp.Mul(*[Yv[t] ** C.counts(b, n)[t] for t in range(n)]))
            if dlt != 0 and not dlt.is_number: gens.append(sp.expand(dlt ** 2))
    return yv, list(K), rows, eqs, gens

def multipliers(gens, D):
    out = []
    for d in range(0, D + 1):
        for comb in itertools.combinations_with_replacement(range(len(gens)), d):
            out.append(comb)
    return out

def find(net, pat, D):
    yv, K, rows, eqs, gens = case(net, pat)
    vars_ = yv + K
    mults = multipliers(gens, D)
    mpoly = [sp.expand(sp.Mul(*[gens[j] for j in comb])) for comb in mults]
    cols = []  # (kind, index, mult)
    polys = []
    for j, r in enumerate(rows):
        for mi, m in enumerate(mpoly): cols.append(("row", j, mi)); polys.append(sp.expand(m * r))
    for r, k in enumerate(K):
        for mi, m in enumerate(mpoly): cols.append(("k", r, mi)); polys.append(sp.expand(m * k))
    ymon = [sp.Mul(*c) for d in range(0, D + 1) for c in itertools.combinations_with_replacement(yv, d)] if yv else [sp.Integer(1)]
    for i, e in enumerate(eqs):
        for mi, m in enumerate(ymon): cols.append(("eq", i, mi)); polys.append(sp.expand(m * e))
    P = [sp.Poly(p, *vars_).as_dict() for p in polys]
    allm = sorted({m for d in P for m in d}); idx = {m: i for i, m in enumerate(allm)}
    A = np.zeros((len(allm), len(cols)))
    for j, d in enumerate(P):
        for m, c in d.items(): A[idx[m], j] = float(c)
    isrow = np.array([c[0] == "row" for c in cols], float)
    free = [c[0] == "eq" for c in cols]
    res = linprog(np.zeros(len(cols)), A_eq=np.r_[A, isrow[None, :]], b_eq=np.r_[np.zeros(len(allm)), 1.0],
                  bounds=[(None, None) if f else (0, None) for f in free], method="highs")
    if res.status != 0: return None
    supp = [j for j in range(len(cols)) if free[j] or res.x[j] > 1e-10]
    M = sp.Matrix([[sp.Integer(int(round(A[r, c]))) for c in supp] for r in range(len(allm))])
    N = M.nullspace()
    if not N: return None
    B = np.array([[float(v) for v in vec] for vec in N]).T
    coef, *_ = np.linalg.lstsq(B, res.x[supp], rcond=None)
    for den in (1, 2, 4, 8, 16, 64, 256, 1024, 4096, 2 ** 16, 2 ** 20):
        cq = [sp.Rational(round(c * den), den) for c in coef]
        sol = sum((cq[j] * N[j] for j in range(len(N))), sp.zeros(len(supp), 1))
        ok = all(sol[t] >= 0 for t, j in enumerate(supp) if not free[j]) and any(sol[t] > 0 for t, j in enumerate(supp) if cols[j][0] == "row")
        if not ok: continue
        total = sum(sol[t] * polys[j] for t, j in enumerate(supp))
        if sp.expand(total) == 0:
            return {"D": D, "terms": [[cols[j][0], cols[j][1], list(mults[cols[j][2]]) if cols[j][0] != "eq" else str(ymon[cols[j][2]]), str(sol[t])]
                                     for t, j in enumerate(supp) if sol[t] != 0]}
    return None

if __name__ == "__main__":
    from z3_split import patterns
    src, Dmax = sys.argv[1], int(sys.argv[2])
    only = set(sys.argv[3:])
    data = [e for e in json.load(open(src)) if e["status"] == "undecided" and (not only or str(e["id"]) in only)]
    out = {}; tot = ok = 0; t0 = time.time()
    for e in data:
        res = {}
        for pat in patterns(e["n"]):
            cert = None
            for D in range(0, Dmax + 1):
                cert = find(e, pat, D)
                if cert: break
            res[str(pat)] = cert; tot += 1; ok += cert is not None
        out[str(e["id"])] = res
        print(e["id"], sum(v is not None for v in res.values()), "/", len(res), f"{time.time()-t0:.0f}s", flush=True)
    print("CASES CERTIFIED", ok, "of", tot)
    json.dump(out, open(src.replace(".json", f"_certk.json"), "w"), indent=1)
