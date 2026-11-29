"""Farkas certificates with polynomial multipliers in the flux encoding of a reversible pair q.

Sub-case s = sign(g), g = y^a - y^b of pair q (a -> b is reaction q, b -> a is q+1):
 rows (> 0): p_i N_i, p_i U_i with the pair's part replaced by S_iq (psi - phi), S_iq (psi - y_i phi);
             s (psi - phi y^b), s (psi - phi y^a);  k_r > 0 for the other reactions.
 multipliers m(y): products of y_i, p_i (y_i - 1), s*g  (all > 0 in the sub-case), degree <= D.
 certificate: sum c m(y) row + sum e m(y) k_r == 0 identically in (y, k, phi, psi), c, e >= 0,
             some c > 0  =>  0 < 0.
Sub-case g = 0: psi = phi y^b substituted, the two pair rows dropped, and g * (monomial in y) *
  (k_r or phi) added with free coefficients (they vanish on g = 0).
The three sub-cases cover the case exactly (k_q, k_{q+1} > 0 <=> the pair rows, for g != 0).
Usage: cert_flux.py <classification.json> <certk.json to fill> <Dmax> [pairs...]"""
import itertools, json, sys, time
import numpy as np
import sympy as sp
from scipy.optimize import linprog
sys.path.insert(0, "scripts")
import classify as C

def build(net, pat, q, s):
    n = net["n"]; R = C.directed(net)
    assert R[q + 1] == (R[q][1], R[q][0]), "flux needs a genuine reversible pair"
    Y = sp.symbols(f"y0:{n}", positive=True)
    Yv = [1 if p == 0 else Y[i] for i, p in enumerate(pat)]
    others = [r for r in range(len(R)) if r not in (q, q + 1)]
    K = {r: sp.Symbol(f"k{r}", positive=True) for r in others}
    phi, psi = sp.symbols("phi psi")
    mono = lambda a: sp.Mul(*[Yv[j] ** C.counts(a, n)[j] for j in range(n)])
    a, b = R[q]; g = sp.expand(mono(a) - mono(b))
    if s == 0: sub = {psi: phi * mono(b)}
    else: sub = {}
    rows, eqs, gens = [], [], []
    for i, p in enumerate(pat):
        S = [C.counts(bb, n)[i] - C.counts(aa, n)[i] for aa, bb in R]
        Ni = sum(S[r] * K[r] * (mono(R[r][0]) - 1) for r in others) + S[q] * (psi - phi)
        Ui = sum(S[r] * K[r] * (mono(R[r][0]) - Yv[i]) for r in others) + S[q] * (psi - Yv[i] * phi)
        Ni, Ui = sp.expand(Ni.subs(sub)), sp.expand(Ui.subs(sub))
        if p == 0: eqs.append(Ni)
        else:
            rows += [sp.expand(p * Ni), sp.expand(p * Ui)]; gens += [Y[i], sp.expand(p * (Y[i] - 1))]
    if s != 0:
        rows += [sp.expand(s * (psi - phi * mono(b))), sp.expand(s * (psi - phi * mono(a)))]
        gens.append(sp.expand(s * g))
    yv = [Y[i] for i in range(n) if pat[i] != 0]
    lin = list(K.values()) + [phi] + ([psi] if s != 0 else [])
    return yv, list(K.values()), lin, rows, eqs, gens, (g if s == 0 else None), phi

def find(net, pat, q, s, D):
    yv, K, lin, rows, eqs, gens, g0, phi = build(net, pat, q, s)
    if s == 0 and g0.is_number: return None if g0 != 0 else None
    vars_ = yv + lin
    mults = [c for d in range(D + 1) for c in itertools.combinations_with_replacement(range(len(gens)), d)]
    mpoly = [sp.expand(sp.Mul(*[gens[j] for j in c])) for c in mults]
    ymon = [sp.Mul(*c) for d in range(D + 1) for c in itertools.combinations_with_replacement(yv, d)] or [sp.Integer(1)]
    cols, polys, kinds = [], [], []
    for j, r in enumerate(rows):
        for mi, m in enumerate(mpoly): cols.append(("row", j, list(mults[mi]))); polys.append(sp.expand(m * r)); kinds.append("pos_row")
    for k in K:
        for mi, m in enumerate(mpoly): cols.append(("k", str(k), list(mults[mi]))); polys.append(sp.expand(m * k)); kinds.append("pos")
    for i, e in enumerate(eqs):
        for m in ymon: cols.append(("eqN", i, str(m))); polys.append(sp.expand(m * e)); kinds.append("free")
    if s == 0:
        for m in ymon:
            for v in lin: cols.append(("eqg", str(v), str(m))); polys.append(sp.expand(g0 * m * v)); kinds.append("free")
    P = [sp.Poly(p, *vars_).as_dict() for p in polys]
    allm = sorted({m for d in P for m in d}); idx = {m: i for i, m in enumerate(allm)}
    A = np.zeros((len(allm), len(cols)))
    for j, d in enumerate(P):
        for m, c in d.items(): A[idx[m], j] = float(c)
    isrow = np.array([k == "pos_row" for k in kinds], float)
    res = linprog(np.zeros(len(cols)), A_eq=np.r_[A, isrow[None, :]], b_eq=np.r_[np.zeros(len(allm)), 1.0],
                  bounds=[(None, None) if k == "free" else (0, None) for k in kinds], method="highs")
    if res.status != 0: return None
    supp = [j for j in range(len(cols)) if kinds[j] == "free" or res.x[j] > 1e-10]
    M = sp.Matrix([[sp.Integer(int(round(A[r, c]))) for c in supp] for r in range(len(allm))])
    N = M.nullspace()
    if not N: return None
    B = np.array([[float(v) for v in vec] for vec in N]).T
    coef, *_ = np.linalg.lstsq(B, res.x[supp], rcond=None)
    for den in (1, 2, 4, 8, 16, 64, 256, 1024, 4096, 2 ** 16, 2 ** 20, 2 ** 24):
        cq = [sp.Rational(round(c * den), den) for c in coef]
        sol = sum((cq[j] * N[j] for j in range(len(N))), sp.zeros(len(supp), 1))
        if not all(sol[t] >= 0 for t, j in enumerate(supp) if kinds[j] != "free"): continue
        if not any(sol[t] > 0 for t, j in enumerate(supp) if kinds[j] == "pos_row"): continue
        if sp.expand(sum(sol[t] * polys[j] for t, j in enumerate(supp))) == 0:
            return {"pair": q, "gsign": s, "D": D, "terms": [[*cols[j], str(sol[t])] for t, j in enumerate(supp) if sol[t] != 0]}
    return None

def certify_case(net, pat, Dmax, pairs, budget=600):
    t0 = time.time()
    for q in pairs:
        subs = []
        for s in (1, -1, 0):
            got = None
            for D in range(0, Dmax + 1):
                if time.time() - t0 > budget: return None
                got = find(net, pat, q, s, D)
                if got: break
            if not got: break
            subs.append(got)
        if len(subs) == 3: return {"method": "flux", "pair": q, "subcases": subs}
    return None

if __name__ == "__main__":
    src, cf, Dmax = sys.argv[1], sys.argv[2], int(sys.argv[3])
    nets = {str(e["id"]): e for e in json.load(open(src))}
    certs = json.load(open(cf))
    todo = [(i, p) for i, v in certs.items() for p, c in v.items() if c is None]
    print("missing", len(todo), flush=True)
    for i, p in todo:
        pat = tuple(int(t) for t in p.strip("()").split(",") if t.strip())
        R = C.directed(nets[i]); pairs = [q for q in range(0, len(R) - 1, 2) if R[q + 1] == (R[q][1], R[q][0])]
        t = time.time(); c = certify_case(nets[i], pat, Dmax, pairs)
        if c: certs[i][p] = c; json.dump(certs, open(cf, "w"), indent=1)
        print(i, p, "OK pair %d" % c["pair"] if c else "still missing", f"{time.time()-t:.0f}s", flush=True)
