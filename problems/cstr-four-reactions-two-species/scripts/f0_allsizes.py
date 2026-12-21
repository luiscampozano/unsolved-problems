"""F0 (exploratory): what the known minimal multistationary networks (2 and 3 reversible reactions) say about every
number of reversible reactions on two species: supersets of a known one inherit; the maximal sets that contain none
are the only networks whose uniqueness needs proof (uniqueness for k >= 0 passes to subsets).
Usage: f0_allsizes.py [extra 4-reaction ids found multistationary ...]"""
import itertools, json, sys
sys.path.insert(0, "scripts")
import classify as C
from enumerate import complexes, is_flow, relabel
from f0_classify import OLD, show, tup, canon

RX = [tuple(sorted(p)) for p in itertools.combinations(complexes(2), 2) if not is_flow(*p)]
known = set()
for f in ("classification.json", "classification_r3_n2.json"):
    for e in json.load(open(OLD + f)):
        if e["n"] == 2 and e["status"] == "multistationary": known.add(tup(e))
nets = json.load(open("catalog/networks_r4_n2.json"))
for a in sys.argv[1:]: known.add(tup(nets[int(a)]))
bit = {r: 1 << i for i, r in enumerate(RX)}
masks = set()
for k in known:
    for p in ((0, 1), (1, 0)): masks.add(sum(bit[r] for r in relabel(k, p)))
mini = [m for m in masks if not any(o != m and o & m == o for o in masks)]
free = {s for s in range(1 << 13) if not any(m & s == m for m in mini)}
maxi = [s for s in free if not any((s | 1 << i) in free for i in range(13) if not s >> i & 1)]
S = lambda s: tuple(r for r in RX if s & bit[r])
print("minimal multistationary (up to swap):", len({canon(S(m)) for m in mini}))
for c in sorted({canon(S(m)) for m in mini}, key=lambda c: (len(c), c)): print("  ", len(c), show(c))
print("size: total / multistationary by inheritance / free (up to swap)")
for k in range(1, 14):
    t = {canon(S(s)) for s in range(1 << 13) if bin(s).count("1") == k}; f = {canon(S(s)) for s in free if bin(s).count("1") == k}
    print("  ", k, len(t), len(t) - len(f), len(f))
print("maximal free sets (up to swap):")
for c in sorted({canon(S(m)) for m in maxi}, key=lambda c: (-len(c), c)):
    print("  ", len(c), show(c), "| injective" if C.jacobian_criterion({"n": 2, "reactions": c}) else "")
