"""Second, wider witness search on the networks left undecided by classify.py."""
import json, random, sys
from fractions import Fraction as F
sys.path.insert(0, 'scripts')
import classify as C

VALS = [F(p, q) for p in (1, 2, 3, 5, 7, 10, 20, 50, 100) for q in (1, 2, 3, 10, 100)]
def rand_pt(n, rng):
    return [rng.choice(VALS) for _ in range(n)]
C.rand_pt = rand_pt

if __name__ == "__main__":
    data = json.load(open("catalog/classification.json"))
    rng = random.Random(7)
    found = 0
    for r in data:
        if r["status"] != "undecided":
            continue
        net = {"n": r["n"], "reactions": r["reactions"]}
        w = C.find_witness(net, rng, tries=int(sys.argv[1]) if len(sys.argv) > 1 else 1500)
        if w:
            r["status"], r["witness"] = "multistationary", w
            found += 1
            print("found", r["id"], r["reactions"], flush=True)
    json.dump(data, open("catalog/classification.json", "w"), indent=1)
    print("newly found", found)
