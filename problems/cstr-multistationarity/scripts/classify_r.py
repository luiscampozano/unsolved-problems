"""Classify r-reaction networks (output of enumerate_r.py) and mark inheritance.

For each network: Jacobian criterion, else witness search (as in classify.py).  Each
multistationary network is also checked against the two-reaction catalog: if some embedded
network (keep a subset of species and of reactions, drop trivial and repeated reactions) is
one of the 35 multistationary two-reaction networks, multistationarity is inherited
(Joshi & Shiu, Cor. 4.6).  Multistationary networks with no such embedded network are
candidate new atoms.

Usage: python3 classify_r.py in.json out.json [tries]
"""
import itertools, json, random, sys
sys.path.insert(0, "scripts")
import classify as C
import retry_undecided  # noqa: F401  (wider random points)
from enumerate import relabel

def canon(reactions, species):
    idx = {s: i for i, s in enumerate(sorted(species))}
    rs = set()
    for a, b in reactions:
        a2 = tuple(sorted(idx[s] for s in a if s in idx))
        b2 = tuple(sorted(idx[s] for s in b if s in idx))
        if a2 == b2:
            continue
        rs.add(tuple(sorted((a2, b2))))
    rs = tuple(sorted(rs))
    n = len(species)
    return min(relabel(rs, p) for p in itertools.permutations(range(n))), len(rs)

def two_reaction_catalog():
    data = json.load(open("catalog/classification.json"))
    ms = set()
    for r in data:
        if r["status"] == "multistationary":
            c, _ = canon([tuple(map(tuple, x)) for x in r["reactions"]], range(r["n"]))
            ms.add(c)
    return ms

def inherited(net, ms):
    n = net["n"]
    rx = [tuple(map(tuple, x)) for x in net["reactions"]]
    for k in range(1, n + 1):
        for S in itertools.combinations(range(n), k):
            for R in itertools.combinations(rx, 2):
                used = set()
                for a, b in R:
                    used |= set(a) | set(b)
                if not set(S) <= used:
                    continue
                c, nr = canon(R, S)
                if nr == 2 and c in ms:
                    return True
    return False

if __name__ == "__main__":
    nets = json.load(open(sys.argv[1]))
    tries = int(sys.argv[3]) if len(sys.argv) > 3 else 600
    ms = two_reaction_catalog()
    rng = random.Random(11)
    out, tally = [], {}
    for idx, net in enumerate(nets):
        inh = inherited(net, ms)
        if C.jacobian_criterion(net):
            status, wit = "injective", None
        else:
            wit = C.find_witness(net, rng, tries=tries)
            status = "multistationary" if wit else "undecided"
        key = status + ("/inherited" if status == "multistationary" and inh else "/new" if status == "multistationary" else "")
        if status == "undecided" and inh:
            key = "undecided-but-inherited"
        tally[key] = tally.get(key, 0) + 1
        out.append({"id": idx, **net, "status": status, "inherited": inh, "witness": wit})
        if idx % 100 == 0:
            print(idx, tally, flush=True)
    json.dump(out, open(sys.argv[2], "w"), indent=1)
    print("final", tally)
