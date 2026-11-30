"""Fast version of cert_kk.py: same certificates (multipliers = products of the generators times up
to KDEG rate constants), but the LP is built with dictionary polynomials and a sparse matrix instead
of sympy expansions, so higher degrees fit in memory. The result is made exact over Q and checked
as an exact polynomial identity (Fractions) before it is returned; lean_certs.py checks it again.
Output format identical to cert_kk.find (method "kk")."""
import itertools, sys
from fractions import Fraction
import numpy as np, sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
sys.path.insert(0, "scripts")
import cert_k as CK

def pmul(p, q):
    out = {}
    for a, x in p.items():
        for b, y in q.items():
            e = tuple(i + j for i, j in zip(a, b)); out[e] = out.get(e, 0) + x * y
    return {e: c for e, c in out.items() if c != 0}

def find(net, pat, D, KDEG=2, maxden=2 ** 20, SQ=(), HG=(), NG=()):
    yv, K, rows, eqs, gens = CK.case(net, pat)
    gens = gens + [sp.expand(h) for h in HG]   # extra strictly positive generators (split cells)
    nstrict = len(gens); gens = gens + [sp.expand(q ** 2) for q in SQ] + [sp.expand(g) for g in NG]   # non-strict (>= 0)
    assert not eqs
    V = yv + K; nv = len(V)
    todict = lambda e: {tuple(m): Fraction(int(c.p), int(c.q)) for m, c in sp.Poly(sp.expand(e), *V).as_dict().items()}
    R = [todict(r) for r in rows]; G = [todict(g) for g in gens]
    one = {tuple([0] * nv): Fraction(1)}
    mults = CK.multipliers(gens, D); mp = {(): one}
    for comb in mults:
        if comb not in mp: mp[comb] = pmul(mp[comb[:-1]], G[comb[-1]])
    kmon = [()] + [c for d in range(1, KDEG + 1) for c in itertools.combinations_with_replacement(range(len(K)), d)]
    def kshift(c):
        e = [0] * nv
        for s in c: e[len(yv) + s] += 1
        return tuple(e)
    cols, polys = [], []
    for kind, base in [("row", R), ("k", [{kshift((r,)): Fraction(1)} for r in range(len(K))])]:
        for j, b in enumerate(base):
            for comb in mults:
                bm = pmul(mp[comb], b)
                for c in kmon:
                    sh = kshift(c)
                    polys.append({tuple(x + y for x, y in zip(e, sh)): v for e, v in bm.items()})
                    cols.append((kind, j, comb, c))
    idx = {}
    ri, ci, vals = [], [], []
    for j, p in enumerate(polys):
        for e, v in p.items():
            ri.append(idx.setdefault(e, len(idx))); ci.append(j); vals.append(float(v))
    nr = len(idx)
    isrow = [j for j, c in enumerate(cols) if c[0] == "row" and all(g_ < nstrict for g_ in c[2])]
    ri += [nr] * len(isrow); ci += isrow; vals += [1.0] * len(isrow)
    A = csc_matrix((vals, (ri, ci)), shape=(nr + 1, len(cols)))
    b = np.zeros(nr + 1); b[nr] = 1
    import os, time as _t; T = _t.time(); dbg = os.environ.get("KKDBG")
    if dbg: print("  LP", A.shape, A.nnz, flush=True)
    res = linprog((np.array([1.0 + len(c[2]) + len(c[3]) for c in cols]) if os.environ.get("KKOBJ") else np.zeros(len(cols))), A_eq=A, b_eq=b, bounds=(0, None), method=__import__("os").environ.get("KKLP", "highs"))
    if dbg: print("  LP done", res.status, f"{_t.time()-T:.0f}s", flush=True)
    if res.status != 0: return None
    supp = [j for j in range(len(cols)) if res.x[j] > 1e-10]
    mons = sorted({e for j in supp for e in polys[j]}); mi = {e: i for i, e in enumerate(mons)}
    M = sp.zeros(len(mons), len(supp))
    for t, j in enumerate(supp):
        for e, v in polys[j].items(): M[mi[e], t] = sp.Rational(v.numerator, v.denominator)
    if dbg: print("  support", len(supp), "mons", len(mons), flush=True)
    N = M.nullspace()
    if dbg: print("  nullspace", len(N), f"{_t.time()-T:.0f}s", flush=True)
    if not N: return None
    Bm = np.array([[float(v) for v in vec] for vec in N]).T
    coef, *_ = np.linalg.lstsq(Bm, res.x[supp], rcond=None)
    for den in (1, 2, 4, 8, 16, 64, 256, 1024, 4096, 2 ** 16, maxden):
        cq = [sp.Rational(round(c * den), den) for c in coef]
        sol = sum((cq[j] * N[j] for j in range(len(N))), sp.zeros(len(supp), 1))
        if not all(sol[t] >= 0 for t in range(len(supp))): continue
        if not any(sol[t] > 0 for t, j in enumerate(supp) if cols[j][0] == "row" and all(g_ < nstrict for g_ in cols[j][2])): continue
        tot = {}
        for t, j in enumerate(supp):
            s_ = Fraction(int(sol[t].p), int(sol[t].q))
            for e, v in polys[j].items(): tot[e] = tot.get(e, 0) + s_ * v
        if all(v == 0 for v in tot.values()):
            return {"method": "kk", "D": D, "SQ": [str(q) for q in SQ], "terms": [[cols[j][0], cols[j][1], list(cols[j][2]), list(cols[j][3]), str(sol[t])]
                                                      for t, j in enumerate(supp) if sol[t] != 0]}
    return None

if __name__ == "__main__":
    import json, time, os
    import classify as C
    src, nid, pat = sys.argv[1], sys.argv[2], tuple(eval(sys.argv[3]))
    net = {str(e["id"]): e for e in json.load(open(src))}[nid]
    for D, kd in [tuple(map(int, s.split(","))) for s in sys.argv[4:]]:
        Y = sp.symbols(f"y0:{net['n']}", positive=True)
        SQ = [eval(q, {**{f"y{i}": Y[i] for i in range(net["n"])}}) for q in os.environ.get("KKSQ", "").split(";") if q]
        t = time.time(); c = find(net, pat, D, kd, SQ=SQ)
        print(nid, pat, "D", D, "kd", kd, "FOUND" if c else "no", f"{time.time()-t:.0f}s", flush=True)
        if c: json.dump(c, open(f"/tmp/kk2_{nid}.json", "w")); break
