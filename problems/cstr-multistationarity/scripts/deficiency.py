"""Deficiency theory for the fully open reversible networks (all inflows/outflows 0 <-> X_i added).

All reactions are reversible, so the network is weakly reversible and every linkage class is its
own terminal strong linkage class. With n species the stoichiometric subspace is all of R^n
(the flows), so delta = #complexes - #linkage classes - n.
- Deficiency Zero Theorem (Horn-Jackson-Feinberg): delta = 0 => exactly one positive steady state.
- Deficiency One Theorem (Feinberg 1995): delta_l <= 1 for every linkage class and sum delta_l =
  delta => at most one positive steady state per class, exactly one when weakly reversible.
Here delta_l = #complexes(l) - 1 - rank(reaction vectors of l)."""
import json, sys
import sympy as sp

def analyse(net):
    n = net["n"]
    vec = lambda y: tuple(sum(1 for t in y if t == i) for i in range(n))
    edges = [((0,) * n, tuple(1 if j == i else 0 for j in range(n))) for i in range(n)]
    edges += [(vec(a), vec(b)) for a, b in net["reactions"]]
    comps = sorted({c for e in edges for c in e})
    parent = {c: c for c in comps}
    def find(c):
        while parent[c] != c: parent[c] = parent[parent[c]]; c = parent[c]
        return c
    for a, b in edges: parent[find(a)] = find(b)
    classes = {}
    for c in comps: classes.setdefault(find(c), []).append(c)
    full_rank = sp.Matrix([[b[i] - a[i] for i in range(n)] for a, b in edges]).rank()
    delta = len(comps) - len(classes) - full_rank
    dl = []
    for root, cs in classes.items():
        es = [(a, b) for a, b in edges if find(a) == root]
        r = sp.Matrix([[b[i] - a[i] for i in range(n)] for a, b in es]).rank() if es else 0
        dl.append(len(cs) - 1 - r)
    if delta == 0: verdict = "unique (deficiency zero)"
    elif all(x <= 1 for x in dl) and sum(dl) == delta: verdict = "unique (deficiency one)"
    else: verdict = "not covered"
    return {"delta": delta, "delta_l": dl, "verdict": verdict}

if __name__ == "__main__":
    from collections import Counter
    out = {}
    for src in sys.argv[1:]:
        nets = [e for e in json.load(open(src)) if e["status"] == "undecided" and not e.get("inherited", False)]
        res = {str(e["id"]): analyse(e) for e in nets}
        out[src] = res
        print(src, len(nets), Counter(v["verdict"] for v in res.values()))
    json.dump(out, open("catalog/deficiency.json", "w"), indent=1)
