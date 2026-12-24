"""Phase 6. Short description of the 162 minimal networks: few "boxes" (one reaction chosen from each group) that together give
exactly the list, up to A<->B.  Writes catalog/boxes.json.  The check at the end is exact.  Run from scripts/."""
import json, random
from itertools import product
from crn import *
M = [frozenset(m["set"]) for m in json.load(open("../catalog/minimal.json"))]; can = lambda s: min(tuple(sorted(s)), tuple(sorted(swset(s))))
ALL = {can(s) for s in M}; V = {frozenset(s) for s in M} | {frozenset(swset(s)) for s in M}
good = lambda b: all(len(set(c)) == len(b) and frozenset(c) in V for c in product(*b))
rnd = random.Random(1); boxes = set()
for s in sorted(V, key=sorted):
    for _ in range(40):
        b = [{i} for i in sorted(s)]; ext = [(j, i) for j in range(len(b)) for i in range(N)]; rnd.shuffle(ext)
        for j, i in ext:
            if any(i in t for t in b): continue
            if good(b[:j] + [{i}] + b[j + 1:]): b[j] = b[j] | {i}
        boxes.add(tuple(sorted(tuple(sorted(t)) for t in b)))
cov = {b: {can(c) for c in product(*b)} for b in boxes}; best = None
for _ in range(300):
    left, pick = set(ALL), []
    while left:
        m = max(len(c & left) for c in cov.values()); b = rnd.choice([b for b, c in cov.items() if len(c & left) >= m - (rnd.random() < .2)] ) ; pick.append(b); left -= cov[b]
    for b in list(pick):
        rest = set().union(*[cov[c] for c in pick if c != b]) if len(pick) > 1 else set()
        if rest >= ALL: pick.remove(b)
    if best is None or len(pick) < len(best): best = pick
best.sort(key=lambda b: (len(b), [len(t) for t in b], b))
assert set().union(*[cov[b] for b in best]) == ALL and all(good([set(t) for t in b]) for b in best)
json.dump([[list(t) for t in b] for b in best], open("../catalog/boxes.json", "w"))
print("boxes", len(best), "| exactly the 162 networks: True")
if __name__ == "__main__":
    nm = {(0, 0): "0", (1, 0): "A", (0, 1): "B", (2, 0): "2A", (1, 1): "A+B", (0, 2): "2B"}
    for b in best: print(len(cov[b]), len(b), " ; ".join("{" + ", ".join(nm[DIRS[i][0]] + ">" + nm[DIRS[i][1]] for i in t) + "}" for t in b))
