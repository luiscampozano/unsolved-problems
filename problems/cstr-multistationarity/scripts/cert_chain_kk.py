"""Greedy chain of splits with cert_kk2 leaves: find h1 whose cell h1 > 0 has a certificate, then
work inside h1 <= 0 (-h1 as a non-strict generator), and so on, until the remaining cell has one.
Usage: cert_chain_kk.py <classification.json> <id> <pattern> <out.json> [maxlen]"""
import json, os, sys, time
import sympy as sp
os.environ.setdefault("KKLP", "highs-ipm")
sys.path.insert(0, "scripts")
import cert_kk2 as KK, cert_fluxm as CM, classify as C

def leaf(net, pat, HG, NG):
    # smallest certificates first (Lean memory grows fast with the degree)
    for D in range(1, int(os.environ.get("MAXD", "3")) + 1):
        r = KK.find(net, pat, D, int(os.environ.get("KD", "2")), HG=tuple(HG), NG=tuple(NG))
        if r: return r
    return None

if __name__ == "__main__":
    src, nid, pat, out = sys.argv[1], sys.argv[2], tuple(eval(sys.argv[3])), sys.argv[4]
    maxlen = int(sys.argv[5]) if len(sys.argv) > 5 else 5
    net = {str(e["id"]): e for e in json.load(open(src))}[nid]
    n = len(pat); Y = sp.symbols(f"y0:{n}", positive=True)
    dnet = {"n": n, "directed": C.directed(net), "reactions": []}
    cands = [h for h in CM.split_candidates(dnet) if not h.is_number] + [Y[i] - Y[j] for i in range(n) for j in range(i + 1, n)]
    cands += [-h for h in cands]
    if all(p != 0 for p in pat):   # m - 1 has a fixed sign when every z_i is on the same side of 1
        same = len(set(pat)) == 1
        cands = [h for h in cands if not (same and sp.expand(h).as_coefficients_dict().get(1, 0) != 0)]
    if os.environ.get("CAND_ORDER") == "rev": cands = cands[::-1]   # try the split candidates in reverse order
    NG, cells, t0 = [], [], time.time()
    for step in range(maxlen + 1):
        r = leaf(net, pat, [], NG)
        if r:
            cells.append({"HG": [], "NG": [str(g) for g in NG], "cert": r}); print(nid, "closed after", step, "splits", f"{time.time()-t0:.0f}s", flush=True)
            json.dump({"method": "kkchain", "cells": cells}, open(out, "w")); break
        if step == maxlen: print(nid, "FAIL", flush=True); break
        found = None
        for h in cands:
            if any(sp.expand(h + g) == 0 for g in NG): continue
            r = leaf(net, pat, [h], NG)
            if r: found = (h, r); break
        if not found: print(nid, "FAIL no split at step", step, flush=True); break
        h, r = found; print(nid, "step", step, "cell", h, "> 0 closed", f"{time.time()-t0:.0f}s", flush=True)
        cells.append({"HG": [str(h)], "NG": [str(g) for g in NG], "cert": r}); NG = NG + [-h]
