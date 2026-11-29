"""Multi-pair flux certificates: several reversible pairs Q are replaced by their net fluxes at
the same time; the case is split by the sign s_j of every g_j (3^|Q| sub-cases). For s_j != 0 the
pair rows s_j (psi_j - phi_j y^b_j) > 0, s_j (psi_j - phi_j y^a_j) > 0 and the generator s_j g_j are
used; for s_j = 0, psi_j = phi_j y^b_j and multiples of g_j are free. Certificate as in cert_flux.
Usage: cert_fluxm.py <classification.json> <certk.json> <Dmax>"""
import itertools, json, sys, time
import numpy as np
import sympy as sp
from scipy.optimize import linprog
sys.path.insert(0, "scripts")
import classify as C
import os
EXTRA_PAIRS = os.environ.get('EXTRA_PAIRS') == '1'

def build(net, pat, Q, S_, H=(), HS=()):
    n = net["n"]; R = C.directed(net)
    assert all(R[q + 1] == (R[q][1], R[q][0]) for q in Q), "flux needs genuine reversible pairs"
    Y = sp.symbols(f"y0:{n}", positive=True)
    Yv = [1 if p == 0 else Y[i] for i, p in enumerate(pat)]
    inQ = {r for q in Q for r in (q, q + 1)}
    others = [r for r in range(len(R)) if r not in inQ]
    K = {r: sp.Symbol(f"k{r}", positive=True) for r in others}
    PH = {q: sp.Symbol(f"phi{q}") for q in Q}; PS = {q: sp.Symbol(f"psi{q}") for q in Q}
    mono = lambda a: sp.Mul(*[Yv[j] ** C.counts(a, n)[j] for j in range(n)])
    sub = {}; gs = {}; zero_g = []
    for q, s in zip(Q, S_):
        a, b = R[q]; gs[q] = sp.expand(mono(a) - mono(b))
        if s == 0: sub[PS[q]] = PH[q] * mono(b); zero_g.append(q)
    rows, eqs, gens = [], [], []
    for i, p in enumerate(pat):
        Sr = [C.counts(bb, n)[i] - C.counts(aa, n)[i] for aa, bb in R]
        Ni = sum(Sr[r] * K[r] * (mono(R[r][0]) - 1) for r in others) + sum(Sr[q] * (PS[q] - PH[q]) for q in Q)
        Ui = sum(Sr[r] * K[r] * (mono(R[r][0]) - Yv[i]) for r in others) + sum(Sr[q] * (PS[q] - Yv[i] * PH[q]) for q in Q)
        Ni, Ui = sp.expand(Ni.subs(sub)), sp.expand(Ui.subs(sub))
        if p == 0: eqs.append(Ni)
        else: rows += [sp.expand(p * Ni), sp.expand(p * Ui)]; gens += [Y[i], sp.expand(p * (Y[i] - 1))]
    for q, s in zip(Q, S_):
        if s != 0:
            a, b = R[q]
            rows += [sp.expand(s * (PS[q] - PH[q] * mono(b))), sp.expand(s * (PS[q] - PH[q] * mono(a)))]
            gens.append(sp.expand(s * gs[q]))
    zg = {q: gs[q] for q in zero_g}
    for t, (h, s) in enumerate(zip(H, HS)):
        hh = sp.expand(sp.sympify(h).subs({Y[i]: Yv[i] for i in range(n)}))
        if s != 0: gens.append(sp.expand(s * hh))
        else: zg[f"h{t}"] = hh
    yv = [Y[i] for i in range(n) if pat[i] != 0]
    lin = list(K.values()) + [PH[q] for q in Q] + [PS[q] for q in Q if q not in zero_g]
    return yv, list(K.values()), lin, rows, eqs, gens, zg

def find(net, pat, Q, S_, D, H=(), HS=()):
    yv, K, lin, rows, eqs, gens, zg = build(net, pat, Q, S_, H, HS)
    if any(g == 0 or g.is_number for g in zg.values()):
        if any(g.is_number and g != 0 for g in zg.values()): return {"Q": Q, "S": S_, "D": 0, "terms": [], "empty": True}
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
    for q, g in zg.items():
        for m in ymon:
            for v in lin: cols.append(("eqg", q, str(v), str(m))); polys.append(sp.expand(g * m * v)); kinds.append("free")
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
            return {"Q": list(Q), "S": list(S_), "H": [str(h) for h in H], "HS": list(HS), "D": D, "terms": [[*cols[j], str(sol[t])] for t, j in enumerate(supp) if sol[t] != 0]}
    return None

def certify_case(net, pat, Dmax, budget=600):
    R = C.directed(net); pairs = [q for q in range(0, len(R) - 1, 2) if R[q + 1] == (R[q][1], R[q][0])]; t0 = time.time()
    for size in (2, 3):
        for Q in itertools.combinations(pairs, size):
            subs = []
            for S_ in itertools.product((1, -1, 0), repeat=size):
                got = None
                for D in range(Dmax + 1):
                    if time.time() - t0 > budget: return None
                    got = find(net, pat, Q, S_, D)
                    if got: break
                if not got: break
                subs.append(got)
            if len(subs) == 3 ** size: return {"method": "fluxm", "Q": list(Q), "subcases": subs}
    return None

if __name__ == "__main__":
    src, cf, Dmax = sys.argv[1], sys.argv[2], int(sys.argv[3])
    nets = {str(e["id"]): e for e in json.load(open(src))}
    certs = json.load(open(cf))
    todo = [(i, p) for i, v in certs.items() for p, c in v.items() if c is None]
    print("missing", len(todo), flush=True)
    for i, p in todo:
        pat = tuple(int(t) for t in p.strip("()").split(",") if t.strip())
        t = time.time(); c = certify_case(nets[i], pat, Dmax)
        if c:
            certs = json.load(open(cf)); certs[i][p] = c; json.dump(certs, open(cf, "w"), indent=1)
        print(i, p, "OK Q=%s" % c["Q"] if c else "still missing", f"{time.time()-t:.0f}s", flush=True)


def split_candidates(net):
    """Differences of monomials of the network's complexes (including 1 and the single species)."""
    n = net["n"]; R = C.directed(net)
    Y = sp.symbols(f"y0:{n}", positive=True)
    comps = {tuple(C.counts(c, n)) for a, b in R for c in (a, b)} | {tuple([0] * n)} | {tuple(1 if j == i else 0 for j in range(n)) for i in range(n)}
    monos = [sp.Mul(*[Y[j] ** c[j] for j in range(n)]) for c in sorted(comps)]
    return [sp.expand(m1 - m2) for m1, m2 in itertools.combinations(monos, 2)]

def certify_split(net, pat, Dmax, budget=600):
    """Split by the sign of one candidate polynomial h (and optionally one flux pair)."""
    R = C.directed(net); pairs = [q for q in range(0, len(R) - 1, 2) if R[q + 1] == (R[q][1], R[q][0])]; t0 = time.time()
    Y = sp.symbols(f"y0:{net['n']}", positive=True)
    cands = []
    for h in split_candidates(net):
        hs = sp.expand(h.subs({Y[i]: 1 for i in range(net["n"]) if pat[i] == 0}))
        if hs.is_number or any(sp.expand(hs - c2) == 0 or sp.expand(hs + c2) == 0 for c2 in cands): continue
        cands.append(hs)
    for Q in [()] + [(q,) for q in pairs] + (list(itertools.combinations(pairs, 2)) if EXTRA_PAIRS else []):
        for h in cands:
            subs = []
            for S_ in itertools.product((1, -1, 0), repeat=len(Q)):
                for hs in (1, -1, 0):
                    got = None
                    for D in range(Dmax + 1):
                        if time.time() - t0 > budget: return None
                        got = find(net, pat, Q, S_, D, (h,), (hs,))
                        if got: break
                    if not got: break
                    subs.append(got)
                if len(subs) != 3 * (len(subs) // 3) or not got: break
            if len(subs) == 3 ** (len(Q) + 1): return {"method": "split", "Q": list(Q), "H": [str(h)], "subcases": subs}
    return None
