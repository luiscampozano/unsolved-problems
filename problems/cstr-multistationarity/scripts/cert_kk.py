"""Certificates whose multipliers may also contain one rate constant: sum over rows of
c * m(z) * k_s * row + positive terms m(z) * k_r * k_s, identically zero. Same reduced system as
cert_k.py (rows p_i N_i, p_i U_i > 0, generators z_i, p_i (z_i - 1)); the extra factor k_s lets the
certificate eliminate species the way a hand proof does (dividing by rate constants).
Usage as a module: find(net, pat, D) -> certificate or None."""
import itertools, sys
import numpy as np, sympy as sp
from scipy.optimize import linprog
sys.path.insert(0, "scripts")
import cert_k as CK

def find(net, pat, D, KDEG=1):
    yv, K, rows, eqs, gens = CK.case(net, pat)
    vars_ = yv + K
    mults = CK.multipliers(gens, D)
    mpoly = [sp.expand(sp.Mul(*[gens[j] for j in comb])) for comb in mults]
    kmon = [()] + [c for d in range(1, KDEG + 1) for c in itertools.combinations_with_replacement(range(len(K)), d)]
    kpoly = [sp.Mul(*[K[s] for s in c]) for c in kmon]
    cols, polys = [], []
    for j, r in enumerate(rows):
        for mi, m in enumerate(mpoly):
            for ki, kp in enumerate(kpoly): cols.append(("row", j, mi, ki)); polys.append(sp.expand(m * kp * r))
    for r_, k in enumerate(K):
        for mi, m in enumerate(mpoly):
            for ki, kp in enumerate(kpoly): cols.append(("k", r_, mi, ki)); polys.append(sp.expand(m * kp * k))
    assert not eqs
    P = [sp.Poly(p, *vars_).as_dict() for p in polys]
    allm = sorted({m for d in P for m in d}); idx = {m: i for i, m in enumerate(allm)}
    A = np.zeros((len(allm), len(cols)))
    for j, d in enumerate(P):
        for m, c in d.items(): A[idx[m], j] = float(c)
    isrow = np.array([c[0] == "row" for c in cols], float)
    res = linprog(np.zeros(len(cols)), A_eq=np.r_[A, isrow[None, :]], b_eq=np.r_[np.zeros(len(allm)), 1.0],
                  bounds=[(0, None)] * len(cols), method="highs")
    if res.status != 0: return None
    supp = [j for j in range(len(cols)) if res.x[j] > 1e-10]
    M = sp.Matrix([[sp.Integer(int(round(A[r, c]))) for c in supp] for r in range(len(allm))])
    N = M.nullspace()
    if not N: return None
    B = np.array([[float(v) for v in vec] for vec in N]).T
    coef, *_ = np.linalg.lstsq(B, res.x[supp], rcond=None)
    for den in (1, 2, 4, 8, 16, 64, 256, 1024, 4096, 2 ** 16, 2 ** 20):
        cq = [sp.Rational(round(c * den), den) for c in coef]
        sol = sum((cq[j] * N[j] for j in range(len(N))), sp.zeros(len(supp), 1))
        if not all(sol[t] >= 0 for t in range(len(supp))) or not any(sol[t] > 0 for t, j in enumerate(supp) if cols[j][0] == "row"): continue
        total = sum(sol[t] * polys[j] for t, j in enumerate(supp))
        if sp.expand(total) == 0:
            return {"method": "kk", "D": D, "terms": [[cols[j][0], cols[j][1], list(mults[cols[j][2]]), list(kmon[cols[j][3]]), str(sol[t])]
                                                      for t, j in enumerate(supp) if sol[t] != 0]}
    return None

if __name__ == "__main__":
    import json, time
    sys.path.insert(0, "scripts"); import classify as C
    src, nid, pat = sys.argv[1], sys.argv[2], tuple(eval(sys.argv[3]))
    KDEG = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    net = {str(e["id"]): e for e in json.load(open(src))}[nid]
    for D in range(0, 5):
        t = time.time(); c = find(net, pat, D, KDEG)
        print(nid, pat, "D", D, "FOUND" if c else "no", f"{time.time()-t:.0f}s", flush=True)
        if c: print(json.dumps(c)[:300]); break
