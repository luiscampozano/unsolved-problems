"""Peng (arXiv:2610.32739), Table 1: the 27 bistable networks against the 16 atoms.  The list was typed from the table
as given by Luis Campozano on 2026-12-21 (read with an automatic tool; X = A, Y = B), not from the paper itself."""
import json, sys
sys.path.insert(0, "scripts")
from f0_maximal import SW, show
T = """X→X+Y | 2X→X | X+Y→2X, 2Y→X, 2Y→2X, 2Y→X+Y
X→X+Y | 2X→Y | X+Y→2X, 2Y→X, 2Y→2X, 2Y→X+Y
X→X+Y | 2Y→X | 2X→X+Y, 2X→2Y, X+Y→2Y
X→X+Y | X+Y→X | 2Y→X, 2Y→2X, 2Y→X+Y
X→X+Y | X+Y→Y | 2Y→X, 2Y→2X, 2Y→X+Y
X→2Y | 2X→X | X+Y→2X, 2Y→2X, 2Y→X+Y
X→2Y | 2X→Y | X+Y→2X, 2Y→2X, 2Y→X+Y
X→2Y | X+Y→X | 2Y→2X, 2Y→X+Y
X→2Y | X+Y→Y | 2Y→2X, 2Y→X+Y"""
V = {"X": (0,), "Y": (1,), "2X": (0, 0), "X+Y": (0, 1), "2Y": (1, 1)}
P = lambda r: tuple(V[c] for c in r.strip().split("→"))
nets = [(P(a), P(b), P(c)) for line in T.splitlines() for a, b, cs in [line.split("|")] for c in cs.split(",")]
atoms = [tuple((tuple(a), tuple(b)) for a, b in e["directed"]) for e in json.load(open("catalog/f1_witnesses.json")) if e["kind"] == "atom"]
canon = {min(tuple(sorted(n)), tuple(sorted(map(SW, n)))) for n in nets}
bad = 0
for n in nets:
    hit = [i for i, a in enumerate(atoms) if set(a) <= set(n) or set(map(SW, a)) <= set(n)]
    bad += not hit; print(show(n), "| atoms", hit, "sizes", [len(atoms[i]) for i in hit])
print("networks", len(nets), "different up to A<->B", len(canon), "without an atom", bad)
