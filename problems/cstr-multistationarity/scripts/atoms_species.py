"""Step 4.4b: remove species from the minimal cores (embedded networks).

For each core (three species) and each species s, delete s from every complex, drop reactions
that become trivial and merge duplicates. If the embedded network is multistationary (exact
witness), the core is not an atom of multistationarity in the sense of Joshi & Shiu: it inherits
from a smaller fully open network. It suffices to delete one species at a time, because
multistationarity of a fully open network is inherited by every network that embeds it."""
import json, random, sys
sys.path.insert(0, "scripts")
import classify as C
import detsign_search as D
import numpy as np
orig = C.directed
C.directed = lambda net: net["directed"] if "directed" in net else orig(net)
IDX = {"A": 0, "B": 1, "C": 2}
def cx(s):
    s = s.strip()
    if s == "0": return ()
    out = []
    for t in s.split("+"):
        t = t.strip(); out += [IDX[t[1]]] * 2 if t[0] == "2" else [IDX[t]]
    return tuple(sorted(out))
L = "ABC"
def fmt(y):
    if not y: return "0"
    return " + ".join(f"2{L[i]}" if y.count(i) == 2 else L[i] for i in sorted(set(y)))
def embed(rx, s):
    keep = [i for i in range(3) if i != s]; m = {i: j for j, i in enumerate(keep)}
    out = []
    for a, b in rx:
        a2 = tuple(sorted(m[i] for i in a if i != s)); b2 = tuple(sorted(m[i] for i in b if i != s))
        if a2 != b2 and (a2, b2) not in out: out.append((a2, b2))
    return out
def multistationary(rx, n, rng, nrng):
    if not rx: return None
    net = {"n": n, "directed": rx, "reactions": []}
    if C.jacobian_criterion(net): return None
    w = C.find_witness(net, rng, tries=300)
    if w: return w
    w, _ = D.search(net, nrng, 1500)
    return w
cores = json.load(open("catalog/cores_r3_n3.json"))
rng = random.Random(9); nrng = np.random.default_rng(9)
out = []; atoms = 0
for c in cores:
    rx = [tuple(cx(x) for x in r.split("→")) for r in c["core"].split(";")]
    via = None
    for s in range(3):
        e = embed(rx, s)
        w = multistationary(e, 2, rng, nrng)
        if w:
            M = "AB" if s == 2 else ("AC" if s == 1 else "BC")
            via = {"removed": L[s], "embedded": " ; ".join(f"{fmt(a)} → {fmt(b)}".replace("A", "·").replace("B", "¦").replace("·", M[0]).replace("¦", M[1]) for a, b in e), "witness": w}
            break
    atoms += via is None
    out.append({**c, "atom_candidate": via is None, "inherits_from": via})
    print(c["core"], "->", "ATOM CANDIDATE" if via is None else f"embeds {via['embedded']}", flush=True)
json.dump(out, open("catalog/cores_r3_n3_atoms.json", "w"), indent=1, ensure_ascii=False)
print("cores", len(cores), "atom candidates", atoms)
