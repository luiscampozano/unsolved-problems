"""Enumerate bimolecular reversible two-reaction networks (Joshi & Shiu, arXiv:1108.5238, Sec. 6).

A complex is a multiset of at most two species (0, A, 2A, A+B).
A non-flow reversible reaction is an unordered pair {y, y'} of distinct complexes that is
not a flow reaction 0 <-> X.  A network is a set of two distinct such reactions in which
every species appears, counted up to relabeling of species.  Networks whose two reactions
share no species ("decoupled") are kept: the paper's per-molecularity totals include them.

Output: catalog/networks.json, a list of networks, each as two reactions [[y, y'], [y, y']]
with complexes written as sorted tuples of species indices.
"""
import itertools, json, sys
from collections import Counter

def complexes(n):
    out = [()]
    out += [(i,) for i in range(n)]
    out += [(i, j) for i in range(n) for j in range(i, n)]
    return out

def is_flow(a, b):
    return (len(a) == 0 and len(b) == 1) or (len(b) == 0 and len(a) == 1)

def species_of(r):
    return set(r[0]) | set(r[1])

def relabel(net, p):
    def c(y):
        return tuple(sorted(p[i] for i in y))
    rs = []
    for a, b in net:
        a2, b2 = c(a), c(b)
        rs.append(tuple(sorted((a2, b2))))
    return tuple(sorted(rs))

def molecularity(net):
    return sum(len(a) + len(b) for a, b in net)

def enumerate_all(maxn=8):
    seen = set()
    nets = []
    for n in range(1, maxn + 1):
        cs = complexes(n)
        rxns = [tuple(sorted((a, b))) for a, b in itertools.combinations(cs, 2) if not is_flow(a, b)]
        for r1, r2 in itertools.combinations(rxns, 2):
            s1, s2 = species_of(r1), species_of(r2)
            if s1 | s2 != set(range(n)):
                continue
            net = (r1, r2)
            canon = min(relabel(net, p) for p in itertools.permutations(range(n)))
            if canon in seen:
                continue
            seen.add(canon)
            nets.append({"n": n, "reactions": [list(map(list, r)) for r in canon], "m": molecularity(canon)})
    return nets

if __name__ == "__main__":
    nets = enumerate_all()
    print("total", len(nets))
    print("by total molecularity", sorted(Counter(x["m"] for x in nets).items()))
    json.dump(nets, open(sys.argv[1] if len(sys.argv) > 1 else "networks.json", "w"))
