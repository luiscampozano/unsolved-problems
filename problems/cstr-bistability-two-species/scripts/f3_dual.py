"""Phase 3. Maximal sets that contain none of the sets of catalog/minimal.json (Berge transversals), and a search in each.
If a maximal set is bistable, it is shrunk and the list is incomplete.  Usage: f3_dual.py [starts] [seed]"""
import sys, json, time
from multiprocessing import Pool
from twopt import *
ST, SEED = [int(a) for a in sys.argv[1:3]] if len(sys.argv) > 2 else (300, 1)
U = [i for i in range(N) if DIRS[i][0] != (0, 0)]


def maximal(pos):
    full = sum(1 << i for i in U); T = [0]
    for p in sorted(pos, key=len):
        pm = sum(1 << i for i in p)
        hit = [t for t in T if t & pm]; new = sorted({t | (1 << e) for t in T if not t & pm for e in p}, key=lambda t: bin(t).count("1"))
        new = [t for t in new if not any(h & t == h for h in hit)]; keep = []
        for t in new:
            if not any(h & t == h for h in keep): keep.append(t)
        T = hit + keep
    return sorted(tuple(i for i in U if not t >> i & 1) for t in T)


def shrink(S, w, z):
    ch = True
    while ch:
        ch = False
        for s in S:
            T = [t for t in S if t != s]; v, z = climb(T, 60, 2000, SEED)
            e = confirm2(T, z) if v > 0 else None
            if e: S, w, ch = tuple(T), e, True; break
    return S, w


def job(S):
    v, z = climb(S, ST, 4000, SEED)
    e = confirm2(S, z) if v > 0 else None
    return S, v, shrink(S, e, z) if e else None


if __name__ == "__main__":
    pos = {tuple(w["set"]) for w in json.load(open("../catalog/minimal.json"))}
    full = {q for p in pos for q in (tuple(sorted(p)), swset(p))}
    Ms = sorted({canon(m) for m in maximal(full)})
    at = [set(IDX[(tuple(a), tuple(b))] for a, b in r) for r in json.load(open("../catalog/atoms16.json"))]
    at += [{SW[i] for i in a} for a in at]
    with Pool(4) as pool: r = pool.map(job, Ms, chunksize=1)
    new = [e for _, _, e in r if e]
    print("minimal", len(pos), "| maximal sets", len(Ms), "| new bistable sets inside them", len(new), new)
    json.dump([dict(id=i, set=list(m), network=sname(m), atom=any(a <= set(m) for a in at)) for i, m in enumerate(Ms, 1)], open("../catalog/maximal.json", "w"), indent=0)
    print("maximal sets that contain a multistationarity atom", sum(any(a <= set(m) for a in at) for m in Ms))
