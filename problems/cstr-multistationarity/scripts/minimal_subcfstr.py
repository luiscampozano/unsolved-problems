"""For the networks marked "new" in a classification file, find the minimal multistationary
sub-CFSTRs: keep a subset of the directed reactions (and of the species), add all flows, and test
each with the Jacobian criterion and a witness search.  Reports, per network, the smallest
multistationary sub-CFSTRs found (number of directed reactions).

Usage: python3 minimal_subcfstr.py classification.json [tries]
"""
import itertools, json, random, sys
sys.path.insert(0, 'scripts')
import classify as C

orig_directed = C.directed
C.directed = lambda net: net["directed"] if "directed" in net else orig_directed(net)

def fmt(y, letters="ABCDEFGH"):
    from collections import Counter
    if not y:
        return "0"
    c = Counter(y)
    return " + ".join((str(v) if v > 1 else "") + letters[k] for k, v in sorted(c.items()))

src = sys.argv[1]
tries = int(sys.argv[2]) if len(sys.argv) > 2 else 300
data = json.load(open(src))
rng = random.Random(5)
report = {}
for r in data:
    if r["status"] != "multistationary" or r.get("inherited", True):
        continue
    full = orig_directed({"n": r["n"], "reactions": r["reactions"]})
    found = []
    for size in range(1, len(full)):
        for sub in itertools.combinations(full, size):
            net = {"n": r["n"], "directed": [tuple(map(tuple, x)) for x in sub], "reactions": []}
            used = set()
            for a, b in sub:
                used |= set(a) | set(b)
            if C.jacobian_criterion(net):
                continue
            w = C.find_witness(net, rng, tries=tries)
            if w:
                found.append(" ; ".join(f"{fmt(a)} → {fmt(b)}" for a, b in sub))
        if found:
            break
    report[r["id"]] = found
    print(r["id"], " ; ".join(f"{fmt(a)} ⇄ {fmt(b)}" for a, b in r["reactions"]), "->", found if found else "no proper multistationary sub-CFSTR found", flush=True)
json.dump(report, open(src.replace(".json", "_minimal.json"), "w"), indent=1)
