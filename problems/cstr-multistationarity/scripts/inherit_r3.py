"""Recompute inheritance for the three-reaction networks on three species.

Known multistationary networks: the 35 two-reaction ones and the 81 three-reaction ones on two
species.  A three-species network inherits multistationarity if some embedded network (subset of
species, subset of reactions, trivial and repeated reactions dropped) is one of them.
"""
import itertools, json, sys
sys.path.insert(0, "scripts")
from classify_r import canon

known = set()
for src in ["catalog/classification.json", "catalog/classification_r3_n2.json"]:
    for r in json.load(open(src)):
        if r["status"] == "multistationary":
            c, _ = canon([tuple(map(tuple, x)) for x in r["reactions"]], range(r["n"]))
            known.add(c)

def inherited(net):
    n = net["n"]
    rx = [tuple(map(tuple, x)) for x in net["reactions"]]
    for k in range(1, n):
        for S in itertools.combinations(range(n), k):
            for nr in (2, 3):
                for R in itertools.combinations(rx, nr):
                    c, m = canon(R, S)
                    if m == nr and c in known:
                        return True
    for R in itertools.combinations(rx, 2):
        used = set().union(*(set(a) | set(b) for a, b in R))
        c, m = canon(R, sorted(used))
        if m == 2 and c in known:
            return True
    return False

data = json.load(open("catalog/classification_r3_n3.json"))
tally = {}
for r in data:
    r["inherited"] = inherited(r)
    key = r["status"] + ("/inherited" if r["inherited"] else "/new")
    tally[key] = tally.get(key, 0) + 1
json.dump(data, open("catalog/classification_r3_n3.json", "w"), indent=1)
print(tally)
