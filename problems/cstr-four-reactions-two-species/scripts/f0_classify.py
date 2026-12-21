"""F0: preliminary classification of the 370 networks (4 reversible reactions, 2 species).

1. Independent count: 715 subsets of 13 reactions, and Burnside for the swap A<->B.
2. inherited  = contains a two- or three-reaction multistationary network of the previous paper
   (two-species part of the r=2 catalog and the 81 two-species r=3 networks).
3. injective  = all coefficients of det(-J) have one sign (Craciun-Feinberg).
4. open       = the rest.
Reads the previous paper's catalogs (read only). Output: catalog/f0_classification.json"""
import itertools, json, math, sys
from collections import Counter
sys.path.insert(0, "scripts")
import classify as C
from enumerate import complexes, is_flow, relabel

OLD = "../cstr-multistationarity/catalog/"
NAME = {(): "0", (0,): "A", (1,): "B", (0, 0): "2A", (0, 1): "A+B", (1, 1): "2B"}
def show(rs): return " ; ".join(f"{NAME[a]} ⇄ {NAME[b]}" for a, b in rs)
def tup(net): return tuple(tuple(map(tuple, x)) for x in net["reactions"])
def canon(rs): return min(relabel(rs, p) for p in ((0, 1), (1, 0)))

if __name__ == "__main__":
    RX = [tuple(sorted(p)) for p in itertools.combinations(complexes(2), 2) if not is_flow(*p)]
    subs = list(itertools.combinations(RX, 4))
    fixed = sum(relabel(s, (1, 0)) == tuple(sorted(s)) for s in subs)
    nets = json.load(open("catalog/networks_r4_n2.json"))
    print("reactions", len(RX), "subsets", len(subs), "swap-invariant", fixed, "Burnside", (len(subs) + fixed) // 2, "enumerated", len(nets))
    assert len(RX) == 13 and len(subs) == math.comb(13, 4) and {canon(s) for s in subs} == {tup(n) for n in nets} and len(nets) == (len(subs) + fixed) // 2
    known = {}
    for f, tag in (("classification.json", 2), ("classification_r3_n2.json", 3)):
        for e in json.load(open(OLD + f)):
            if e["n"] == 2 and e["status"] == "multistationary": known[canon(tup(e))] = (tag, e["id"])
    print("known multistationary on two species:", Counter(t for t, _ in known.values()))
    out = []
    for i, n in enumerate(nets):
        rs = tup(n)
        par = sorted(known[c] for k in (2, 3) for s in itertools.combinations(rs, k) if (c := canon(s)) in known)
        inj = C.jacobian_criterion(n)
        assert not (inj and par), i
        out.append({"id": i, **n, "name": show(rs), "class": "inherited" if par else "injective" if inj else "open", "parents": par})
    print(Counter(e["class"] for e in out))
    print("inherited only through r=3:", sum(e["class"] == "inherited" and all(p[0] == 3 for p in e["parents"]) for e in out))
    json.dump(out, open("catalog/f0_classification.json", "w"), indent=1, ensure_ascii=False)
    for e in out:
        if e["class"] != "inherited": print(e["id"], e["class"], e["name"])
