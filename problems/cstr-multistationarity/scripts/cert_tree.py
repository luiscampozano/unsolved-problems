"""Certificate search with a tree of sign splits (several monomial differences), used for the
hardest sub-networks of the atom search. Each leaf is a cert_fluxm certificate (exactly checked
there). Usage: cert_tree.py <out.json> <directed as python literal> <pattern> [Q]"""
import sys, json, itertools, time, ast, sympy as sp
sys.path.insert(0, "scripts")
import classify as C
orig = C.directed
C.directed = lambda net: [tuple(map(tuple, r)) for r in net["directed"]] if "directed" in net else orig(net)
import cert_fluxm as CM

def leaf(net, pat, Q, S_, H, HS, Dmax=4):
    for D in range(Dmax + 1):
        g = CM.find(net, pat, Q, S_, D, tuple(H), tuple(HS))
        if g: return g
    return None

def solve(net, pat, Q, S_, H, HS, cands, depth):
    g = leaf(net, pat, Q, S_, H, HS)
    if g: return {"leaf": g}
    if depth == 0: return None
    for h in cands:
        if any(sp.expand(h - x) == 0 or sp.expand(h + x) == 0 for x in H): continue
        subs = {}
        for s in (1, -1, 0):
            r = solve(net, pat, Q, S_, H + [h], HS + [s], cands, depth - 1 if s != 0 else 0)
            if r is None: break
            subs[s] = r
        if len(subs) == 3: return {"split": str(h), "subs": {str(k): v for k, v in subs.items()}}
    return None

if __name__ == "__main__":
    out = sys.argv[1]; R = [tuple(map(tuple, r)) for r in ast.literal_eval(sys.argv[2])]
    pat = ast.literal_eval(sys.argv[3]); net = {"n": len(pat), "directed": R, "reactions": []}
    pairs = [q for q in range(0, len(R) - 1, 2) if R[q + 1] == (R[q][1], R[q][0])]
    Y = sp.symbols(f"y0:{len(pat)}", positive=True)
    cands = CM.split_candidates(net) + [Y[i] - Y[j] for i in range(len(pat)) for j in range(i + 1, len(pat))]
    seen = []
    for c in cands:
        if c.is_number or any(sp.expand(c - x) == 0 or sp.expand(c + x) == 0 for x in seen): continue
        seen.append(c)
    import os
    order = os.environ.get("QORDER", "single")
    Qs = [(q,) for q in pairs] + [()] + list(itertools.combinations(pairs, 2))
    if order == "pairs": Qs = list(itertools.combinations(pairs, 2)) + [(q,) for q in pairs]
    depth = int(os.environ.get("DEPTH", "3"))
    for Q in Qs:
        res = {}; t0 = time.time()
        for S_ in itertools.product((1, -1, 0), repeat=len(Q)):
            r = solve(net, pat, Q, S_, [], [], seen, depth)
            print(Q, S_, "ok" if r else "FAIL", f"{time.time()-t0:.0f}s", flush=True)
            if r is None: break
            res[str(S_)] = r
        if len(res) == 3 ** len(Q):
            json.dump({"directed": [list(map(list, r)) for r in R], "pat": list(pat), "Q": list(Q), "tree": res}, open(out, "w"), default=str)
            print("CERTIFIED", Q); break
