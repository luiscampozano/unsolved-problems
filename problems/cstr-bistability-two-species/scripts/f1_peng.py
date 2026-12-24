"""Phase 1. Peng's class (complexes A,B,2A,A+B,2B; at most three directed reactions; up to A<->B): own enumeration,
own search in ALL 681 networks, exact witnesses, comparison with his Table 1 (catalog/peng27.json, read only at the end)."""
import json, time
from itertools import combinations
from multiprocessing import Pool
from twopt import *


def job(S):
    if not S: return S, -1, None          # no reactions: linear system, one state
    v, z = climb(S, 300, 1500, 7)
    return S, v, (confirm2(S, z) if v > 0 else None)


if __name__ == "__main__":
    t = time.time(); inner = [i for i in range(N) if (0, 0) not in DIRS[i]]
    assert len(inner) == 20
    nets = sorted({canon(c) for m in range(4) for c in combinations(inner, m)}, key=lambda s: (len(s), s))
    print("networks", len(nets), [sum(len(s) == m for s in nets) for m in range(4)])
    with Pool(4) as p: out = p.map(job, nets, chunksize=4)
    pos = sorted(S for S, v, w in out if w)
    print("bistable with exact witness", len(pos), [sum(len(s) == m for s in pos) for m in range(4)])
    print("no witness found", len(nets) - len(pos), "| largest value among them %.1e" % max(v for S, v, w in out if not w))
    peng = sorted(canon([IDX[(tuple(a), tuple(b))] for a, b in r]) for r in json.load(open("../catalog/peng27.json")))
    print("Peng's table", len(set(peng)), "| same list:", peng == pos, "|", round(time.time() - t), "s")
