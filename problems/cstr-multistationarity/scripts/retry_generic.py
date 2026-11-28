"""Wider witness search on the undecided networks of any classification file.

Usage: python3 retry_generic.py classification.json tries
"""
import json, random, sys
from fractions import Fraction as F
sys.path.insert(0, 'scripts')
import classify as C

VALS = [F(p, q) for p in (1, 2, 3, 5, 7, 10, 20, 50, 100, 1000) for q in (1, 2, 3, 10, 100, 1000)]
C.rand_pt = lambda n, rng: [rng.choice(VALS) for _ in range(n)]

src, tries = sys.argv[1], int(sys.argv[2])
data = json.load(open(src))
rng = random.Random(99)
found = 0
for r in data:
    if r["status"] != "undecided":
        continue
    w = C.find_witness({"n": r["n"], "reactions": r["reactions"]}, rng, tries=tries)
    if w:
        r["status"], r["witness"] = "multistationary", w
        found += 1
        print("found", r["id"], r["reactions"], flush=True)
json.dump(data, open(src, "w"), indent=1)
print("newly found", found)
