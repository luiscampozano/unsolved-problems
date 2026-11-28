"""Closure: reduce every non-atom core to atoms by deleting reactions (Z3), until each piece is an
atom (every one-reaction and one-species deletion is unique). New atoms are added to the list."""
import json, itertools, sys
sys.path.insert(0, "scripts")
import classify as C
orig = C.directed
C.directed = lambda net: [tuple(map(tuple, r)) for r in net["directed"]] if "directed" in net else orig(net)
import z3_unique3 as Z
from z3_atoms import cx, IDX, embed
L = "ABC"
def fmt(y): return "0" if not y else " + ".join(f"2{L[i]}" if list(y).count(i) == 2 else L[i] for i in sorted(set(y)))
def show(rx): return " ; ".join(f"{fmt(a)} → {fmt(b)}" for a, b in rx)
def canon(rx, n):
    return min(tuple(sorted((tuple(sorted(p[i] for i in a)), tuple(sorted(p[i] for i in b))) for a, b in rx)) for p in itertools.permutations(range(n)))
memo = {}
def q(rx, n):
    if not rx: return "unique"
    key = (n, canon(rx, n))
    if key not in memo: memo[key] = Z.query({"n": n, "directed": list(rx), "reactions": []}, 20000)[0]
    return memo[key]
atoms = {}; unresolved = []
def reduce(rx, n):
    for i in range(len(rx)):
        sub = rx[:i] + rx[i + 1:]
        v = q(sub, n)
        if v == "multistationary": return reduce(sub, n)
    dels = [q(rx[:i] + rx[i + 1:], n) for i in range(len(rx))]
    sps = [q(embed(rx, s, n), n - 1) for s in range(n)]
    if all(v == "unique" for v in dels + sps): atoms[(n, canon(rx, n))] = show(rx)
    else: unresolved.append(show(rx))
a = json.load(open("catalog/z3_atoms.json"))
for x in a:
    rx = [tuple(cx(t, IDX) for t in r.split("→")) for r in x["core"].split(";")]
    if x["status"] == "atom (Z3)": atoms[(x["n"], canon(rx, x["n"]))] = x["core"]
    else: reduce(rx, x["n"])
from collections import Counter
print("atoms:", len(atoms), Counter((k[0], len(k[1])) for k in atoms), "unresolved:", len(unresolved))
json.dump(sorted(atoms.values(), key=lambda s: (s.count(";"), s)), open("catalog/atoms_z3.json", "w"), indent=1, ensure_ascii=False)
