"""Cross-checks in Python (not proofs): (1) the size table recomputed from the 16 directed atoms alone;
(2) Peng's class (arXiv:2610.32739): directed reactions among A, B, 2A, A+B, 2B, at most three, up to A<->B."""
import itertools, json, sys
from collections import Counter
sys.path.insert(0, "scripts")
from f0_maximal import DR, SW, show
from f1_coverage import RX, swp
atoms = [tuple((tuple(a), tuple(b)) for a, b in e["directed"]) for e in json.load(open("catalog/f1_witnesses.json")) if e["kind"] == "atom"]
E = {frozenset(a) for a in atoms} | {frozenset(map(SW, a)) for a in atoms}
has = lambda S: any(e <= S for e in E)
tot, ms = Counter(), Counter()
for k in range(1, 14):
    seen = set()
    for c in itertools.combinations(RX, k):
        key = min(c, tuple(sorted(map(swp, c))))
        if key in seen: continue
        seen.add(key); tot[k] += 1; ms[k] += has(frozenset(c) | {(b, a) for a, b in c})
print("reversible, from the 16 atoms: size, total (one-species sets included), multistationary, at most one")
for k in tot: print("  ", k, tot[k], ms[k], tot[k] - ms[k])
D = [r for r in DR if () not in r]; P = Counter(); M = Counter(); names = []
for k in range(4):
    seen = set()
    for c in itertools.combinations(sorted(D), k):
        key = min(c, tuple(sorted(map(SW, c))))
        if key in seen: continue
        seen.add(key); P[k] += 1
        if has(frozenset(c)): M[k] += 1
print("Peng's class: directed reactions", len(D), "networks", dict(P), "total", sum(P.values()), "| contain one of the 16 atoms:", dict(M), sum(M.values()))
print("atoms inside Peng's class:", sum(all(() not in r for r in a) for a in atoms), "of", len(atoms))
