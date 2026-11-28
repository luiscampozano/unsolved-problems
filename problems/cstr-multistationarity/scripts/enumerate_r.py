"""Enumerate bimolecular reversible r-reaction networks on exactly n species, up to relabeling.

Same conventions as enumerate.py (complexes with at most two molecules, no flow reactions
0 <-> X among the non-flow reactions, every species used), generalized to r reactions.

Usage: python3 enumerate_r.py R N out.json
"""
import itertools, json, sys
from collections import Counter
sys.path.insert(0, "scripts")
from enumerate import complexes, is_flow, species_of, relabel, molecularity

def enumerate_rn(r, n):
    cs = complexes(n)
    rxns = [tuple(sorted((a, b))) for a, b in itertools.combinations(cs, 2) if not is_flow(a, b)]
    perms = list(itertools.permutations(range(n)))
    seen, nets = set(), []
    for combo in itertools.combinations(rxns, r):
        used = set().union(*(species_of(x) for x in combo))
        if used != set(range(n)):
            continue
        canon = min(relabel(combo, p) for p in perms)
        if canon in seen:
            continue
        seen.add(canon)
        nets.append({"n": n, "reactions": [list(map(list, x)) for x in canon], "m": molecularity(canon)})
    return nets

if __name__ == "__main__":
    r, n = int(sys.argv[1]), int(sys.argv[2])
    nets = enumerate_rn(r, n)
    print("networks", len(nets), sorted(Counter(x["m"] for x in nets).items()))
    json.dump(nets, open(sys.argv[3], "w"))
