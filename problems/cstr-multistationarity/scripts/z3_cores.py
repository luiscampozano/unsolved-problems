"""Minimal cores and atom check for the networks found multistationary by Z3, using Z3 itself
(sampling misses these). For each network: smallest subsets of directed reactions that are still
multistationary (Z3 sat, model checked exactly); then for each core, remove one species at a time
and ask Z3 whether the embedded network is multistationary."""
import itertools, json, sys
from fractions import Fraction as F
sys.path.insert(0, "scripts")
import classify as C
orig = C.directed
C.directed = lambda net: [tuple(map(tuple, r)) for r in net["directed"]] if "directed" in net else orig(net)
import z3_unique3 as Z
L = "ABC"
def fmt(y): return "0" if not y else " + ".join(f"2{L[i]}" if list(y).count(i) == 2 else L[i] for i in sorted(set(y)))
def show(rx): return " ; ".join(f"{fmt(a)} → {fmt(b)}" for a, b in rx)
def ms(rx, n, t=20000):
    if not rx: return "unique"
    v, _, _ = Z.query({"n": n, "directed": rx, "reactions": []}, t)
    return v
def embed(rx, s, n):
    keep = [i for i in range(n) if i != s]; m = {i: j for j, i in enumerate(keep)}
    out = []
    for a, b in rx:
        a2 = tuple(sorted(m[i] for i in a if i != s)); b2 = tuple(sorted(m[i] for i in b if i != s))
        if a2 != b2 and (a2, b2) not in out: out.append((a2, b2))
    return out
nets = {str(e["id"]): e for e in json.load(open("catalog/classification_r3_n3.json"))}
report = {}
for i in sys.argv[1:]:
    full = orig(nets[i]); cores = []
    for size in range(1, len(full)):
        for sub in itertools.combinations(full, size):
            if ms(list(sub), 3) == "multistationary": cores.append(list(sub))
        if cores: break
    rep = []
    for c in cores:
        emb = {L[s]: ms(embed(c, s, 3), 2) for s in range(3)}
        rep.append({"core": show(c), "directed_reactions": len(c), "remove_species": emb,
                    "atom_candidate": all(v == "unique" for v in emb.values())})
    report[i] = rep
    print(i, json.dumps(rep, ensure_ascii=False), flush=True)
json.dump(report, open("catalog/z3_new_cores.json", "w"), indent=1, ensure_ascii=False)
