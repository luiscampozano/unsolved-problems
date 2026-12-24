"""After the audit.  Compares catalog/peng27.json with Table 1 of arXiv:2610.32739, read from the LaTeX source of the article,
and rebuilds his identifiers (N0438, ...) from the numbering rule stated there.  Standard library only.
The source is not in this repository: download it with
    curl -L https://arxiv.org/e-print/2610.32739 -o peng.tar.gz && mkdir peng && tar xzf peng.tar.gz -C peng
Usage: python3 -I scripts/f7_peng_table.py peng/paper/generated/mechanisms.tex"""
import json, os, re, sys
from itertools import combinations
here = os.path.dirname(os.path.abspath(__file__))
C = {"X": (1, 0), "Y": (0, 1), "2X": (2, 0), "X+Y": (1, 1), "2Y": (0, 2)}
rows = {}
for l in open(sys.argv[1], encoding="utf8"):
    if re.match(r"N\d{4} &", l):
        c = l.replace("\\\\", "").split("&")
        rows[c[0].strip()] = frozenset(tuple(C[z.replace("{", "").replace("}", "").strip()] for z in r.strip().strip("$").split("\\to")) for r in c[1:])
ours = [frozenset(tuple(map(tuple, r)) for r in n) for n in json.load(open(f"{here}/../catalog/peng27.json"))]
sw = lambda s: frozenset((a[::-1], b[::-1]) for a, b in s)
print("rows in Table 1:", len(rows), "| in the catalog:", len(ours))
exact = set(rows.values()) == set(ours); print("same 27 networks, reaction by reaction:", exact)
E = [(a, b) for a in C.values() for b in C.values() if a != b]; pos = {e: i for i, e in enumerate(E)}; idx = lambda s: tuple(sorted(pos[e] for e in s))
reps = [s for m in range(4) for s in combinations(range(20), m) if s <= idx(sw([E[i] for i in s]))]
ids = {f"N{i:04d}": frozenset(E[j] for j in s) for i, s in enumerate(reps)}
good = len(reps) == 681 and all(ids[k] == v for k, v in rows.items()); print("681 classes; his identifiers rebuilt from his rule give the same networks:", good)
sys.exit(not (exact and good and len(rows) == 27))
