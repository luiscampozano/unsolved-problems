"""Tree of sign splits with cert_kk2 leaves. Each split h gives two cells: h > 0 (h is a strict
generator) and h <= 0 (-h is a non-strict generator, so it never supplies the strict term).
Usage: cert_tree_kk.py <classification.json> <id> <pattern> <out.json> [depth]"""
import json, os, sys, time
import sympy as sp
os.environ.setdefault("KKLP", "highs-ipm")
sys.path.insert(0, "scripts")
import cert_kk2 as KK, cert_fluxm as CM, classify as C

def leaf(net, pat, HG, NG):
    for D, kd in ((2, 2), (3, 2)):
        r = KK.find(net, pat, D, kd, HG=tuple(HG), NG=tuple(NG))
        if r: return r
    return None

def solve(net, pat, HG, NG, cands, depth, used):
    r = leaf(net, pat, HG, NG)
    if r: return {"leaf": r, "HG": [str(h) for h in HG], "NG": [str(g) for g in NG]}
    if depth == 0: return None
    for h in cands:
        if str(h) in used: continue
        pos = solve(net, pat, HG + [h], NG, cands, depth - 1, used | {str(h)})
        if pos is None: continue
        neg = solve(net, pat, HG, NG + [-h], cands, depth - 1, used | {str(h)})
        if neg is None: continue
        return {"split": str(h), "pos": pos, "nonpos": neg}
    return None

if __name__ == "__main__":
    src, nid, pat, out = sys.argv[1], sys.argv[2], tuple(eval(sys.argv[3])), sys.argv[4]
    depth = int(sys.argv[5]) if len(sys.argv) > 5 else 3
    net = {str(e["id"]): e for e in json.load(open(src))}[nid]
    n = len(pat); Y = sp.symbols(f"y0:{n}", positive=True)
    dnet = {"n": n, "directed": C.directed(net), "reactions": []}
    cands = [h for h in CM.split_candidates(dnet) if not h.is_number] + [Y[i] - Y[j] for i in range(n) for j in range(i + 1, n)]
    t = time.time(); r = solve(net, pat, [], [], cands, depth, set())
    print(nid, pat, "TREE" if r else "FAIL", f"{time.time()-t:.0f}s", flush=True)
    if r: json.dump({"method": "kktree", "tree": r}, open(out, "w"))
