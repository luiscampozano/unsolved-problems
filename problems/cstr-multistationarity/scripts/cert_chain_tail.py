"""Redo the tail of an existing chain certificate with smaller leaves.

Keeps cells 0..k-1 of <chain.json>, and from the generator set NG of cell k on searches the chain
again (same procedure as cert_chain_kk.py) with leaves of degree at most MAXD (default 2). Used for
cells whose degree-3 certificate is too big for Lean on a 12 GB machine (KKGI_1549, KKGU_21).
Usage: cert_chain_tail.py <classification.json> <id> <pattern> <chain.json> <k> <out.json> [maxlen]"""
import json, os, sys, time
os.environ.setdefault("MAXD", "2")
import sympy as sp
sys.path.insert(0, "scripts")
import cert_chain_kk as CH, cert_fluxm as CM, cert_kk2 as KK, classify as C

# leaves: smallest degree first, and reject certificates too big for Lean on 12 GB
CAP = {1: 10**9, 2: int(os.environ.get("CAP2", "1100")), 3: int(os.environ.get("CAP3", "500"))}
_PR = {}
def pruned(NG):
    """Search with the constraints that actually cut the region (by sampling); the certificate is then
    re-indexed to the full NG list (unused hypotheses are simply not used)."""
    if not os.environ.get("PRUNE"): return list(range(len(NG)))
    key = tuple(str(g) for g in NG)
    if key not in _PR:
        import ng_prune
        _PR[key] = ng_prune.prune(NG, Y, pat)
    return _PR[key]
def kfind(net, pat, D, HG, NG):
    S = pruned(NG)
    r = KK.find(net, pat, D, int(os.environ.get("KD", "2")), HG=tuple(HG), NG=tuple(NG[i] for i in S))
    if r and len(S) < len(NG):
        base = len(KK.CK.case(net, pat)[4]) + len(HG)
        for t in r["terms"]:
            t[2] = [c if c < base else base + S[c - base] for c in t[2]]
    return r
def leaf(net, pat, HG, NG):
    md = int(os.environ.get("MAXD", "2")) if HG else int(os.environ.get("CLOSED", os.environ.get("MAXD", "2")))
    for D in range(1, md + 1):
        r = kfind(net, pat, D, HG, NG)
        if r and len(r["terms"]) <= CAP[D]: return r
    return None
CH.leaf = leaf

src, nid, pat, chain_in, k, out = sys.argv[1], sys.argv[2], tuple(eval(sys.argv[3])), sys.argv[4], int(sys.argv[5]), sys.argv[6]
maxlen = int(sys.argv[7]) if len(sys.argv) > 7 else 12
net = {str(e["id"]): e for e in json.load(open(src))}[nid]
old = json.load(open(chain_in))["cells"]
n = len(pat); Y = sp.symbols(f"y0:{n}", positive=True); loc = {str(y): y for y in Y}
cells = old[:k]
NG = [sp.sympify(g, locals=loc) for g in old[k]["NG"]]
resume = os.environ.get("RESUME")
if resume and os.path.exists(resume):
    cells = json.load(open(resume))["cells"]
    NG = [sp.sympify(g, locals=loc) for g in cells[-1]["NG"]] + [-sp.sympify(cells[-1]["HG"][0], locals=loc)]
    print("resumed with", len(cells), "cells", flush=True)
dnet = {"n": n, "directed": C.directed(net), "reactions": []}
cands = [h for h in CM.split_candidates(dnet) if not h.is_number] + [Y[i] - Y[j] for i in range(n) for j in range(i + 1, n)]
if os.environ.get("EXTRA"):
    cands += [Y[i]*Y[j] - 1 for i in range(n) for j in range(i, n)]
    cands += [Y[i]*Y[j] - Y[k] for i in range(n) for j in range(i, n) for k in range(n) if k not in (i, j)]
if os.environ.get("BOX"):  # cuts at constant levels, inside the pattern's range of each variable
    lv = {-1: [sp.Rational(1, 4), sp.Rational(1, 2), sp.Rational(3, 4)], 1: [sp.Rational(3, 2), 2, 4]}
    if os.environ.get("BOX") == "2":
        lv = {-1: [sp.Rational(k, 8) for k in range(1, 8)], 1: [sp.Rational(5, 4), sp.Rational(3, 2), sp.Rational(7, 4), 2]}
    cands = [Y[i] - c for i in range(n) for c in lv.get(pat[i], [])] + cands
cands += [-h for h in cands]
if all(p != 0 for p in pat):
    same = len(set(pat)) == 1
    cands = [h for h in cands if not (same and sp.expand(h).as_coefficients_dict().get(1, 0) != 0)]
if os.environ.get("EXTRA"):
    ex = [h for h in cands if len(sp.Add.make_args(sp.expand(h))) == 2 and sp.Poly(h, *Y).total_degree() == 2]
    cands = ex + [h for h in cands if h not in ex]
if os.environ.get("REV"): cands = cands[::-1]
if os.environ.get("SEED"):
    import random; random.Random(int(os.environ["SEED"])).shuffle(cands)
t0 = time.time()
for step in range(maxlen + 1):
    r = CH.leaf(net, pat, [], NG)
    if r:
        cells.append({"HG": [], "NG": [str(g) for g in NG], "cert": r})
        print(nid, "closed after", step, "extra splits", f"{time.time()-t0:.0f}s", flush=True)
        json.dump({"method": "kkchain", "cells": cells}, open(out, "w")); break
    if step == maxlen: print(nid, "FAIL", flush=True); break
    found = None
    ok = [h for h in cands if not any(sp.expand(h + g) == 0 or sp.expand(h - g) == 0 for g in NG)]
    if os.environ.get("BAL"):  # only cuts that really split the current region, most balanced first
        import random as _r
        rr = _r.Random(step); fn = [sp.lambdify(Y, g) for g in NG]; pts = []
        while len(pts) < 1500:
            p_ = [rr.uniform(0, 1) if s < 0 else (10 ** rr.uniform(0, 2) if s > 0 else 10 ** rr.uniform(-2, 2)) for s in pat]
            if all(f(*p_) >= -1e-12 for f in fn): pts.append(p_)
        sc = []
        for h in ok:
            f = sp.lambdify(Y, h); fr = sum(1 for p_ in pts if f(*p_) > 0) / len(pts)
            if 0.03 < fr < 0.97: sc.append((abs(fr - 0.5), str(h), h))
        sc.sort(key=lambda t: (t[0], t[1])); ok = [t[2] for t in sc]
        print("  step", step, "splitting candidates", len(ok), flush=True)
    if os.environ.get("TWOPASS"):  # degree 1 for every candidate first (fast), then the full leaf
        for h in ok:
            r = kfind(net, pat, 1, [h], NG)
            if r: found = (h, r); break
    if not found:
        for h in ok:
            r = CH.leaf(net, pat, [h], NG)
            if r: found = (h, r); break
    if not found: print(nid, "FAIL no split at step", step, flush=True); break
    h, r = found
    print(nid, "step", step, "cell", h, "> 0 closed, terms", len(r["terms"]), f"{time.time()-t0:.0f}s", flush=True)
    cells.append({"HG": [str(h)], "NG": [str(g) for g in NG], "cert": r}); NG = NG + [-h]
    json.dump({"method": "kkchain", "cells": cells}, open(out + ".partial", "w"))
