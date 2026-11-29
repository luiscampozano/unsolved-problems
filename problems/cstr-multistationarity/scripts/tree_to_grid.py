"""Turn a tree certificate (cert_tree.py) into a flat "split" certificate over the grid of signs of
all split polynomials of the tree, so that lean_certs.py can use it unchanged. A leaf found for a
region stays valid in every subregion; generator indices are remapped by polynomial identity and
zero-fact keys h<t> by split polynomial. lean_certs.py re-checks every cell as an exact identity, and Lean checks it again."""
import itertools, json, sys
import sympy as sp
sys.path.insert(0, "scripts")
import classify as C
orig = C.directed
C.directed = lambda net: [tuple(map(tuple, r)) for r in net["directed"]] if "directed" in net else orig(net)
import cert_fluxm as CM

def splits_of(t, acc):
    if "leaf" in t: return
    if t["split"] not in acc: acc.append(t["split"])
    for v in t["subs"].values(): splits_of(v, acc)

def leaf_for(t, signs):
    while "leaf" not in t:
        t = t["subs"][str(signs[t["split"]])]
    return t["leaf"]

def convert(net, pat, Q, tree):
    Hall = []
    for v in tree.values(): splits_of(v, Hall)
    Y = sp.symbols(f"y0:{net['n']}", positive=True); loc = {str(y): y for y in Y}
    key = lambda e: sp.srepr(sp.expand(e))
    subs = []
    for S_ in itertools.product((1, -1, 0), repeat=len(Q)):
        root = tree[str(S_)]
        for HS in itertools.product((1, -1, 0), repeat=len(Hall)):
            lf = leaf_for(root, dict(zip(Hall, HS)))
            gl = CM.build(net, pat, Q, S_, [sp.sympify(h, locals=loc) for h in lf["H"]], lf["HS"])[5]
            gg = CM.build(net, pat, Q, S_, [sp.sympify(h, locals=loc) for h in Hall], HS)[5]
            pos = {key(g): i for i, g in enumerate(gg)}
            terms = []
            for t in lf["terms"]:
                t = list(t)
                if t[0] in ("row", "k"): t[2] = [pos[key(gl[j])] for j in t[2]]
                elif t[0] == "eqg" and isinstance(t[1], str) and t[1].startswith("h"):
                    t[1] = "h%d" % Hall.index(lf["H"][int(t[1][1:])])
                terms.append(t)
            subs.append({"Q": list(Q), "S": list(S_), "H": Hall, "HS": list(HS), "D": lf["D"], "terms": terms})
    return {"method": "split", "Q": list(Q), "H": Hall, "subcases": subs}

if __name__ == "__main__":
    import ast
    d = json.load(open(sys.argv[1]))
    net = {"n": 3, "directed": [tuple(map(tuple, r)) for r in d["directed"]], "reactions": []}
    cert = convert(net, tuple(d["pat"]), tuple(d["Q"]), d["tree"])
    json.dump(cert, open(sys.argv[2], "w"))
    print(len(cert["H"]), "splits,", len(cert["subcases"]), "cells")
