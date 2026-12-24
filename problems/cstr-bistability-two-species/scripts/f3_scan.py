"""Phase 3. All sets of m reactions (sources other than 0: a reaction 0->C only adds inflow), up to A<->B, that contain an
atom of multistationarity and no smaller bistable set found before.  Usage: f3_scan.py [starts] [seed].
Writes catalog/minimal.json: every set with an exact rational witness (constants, flows, two stable states)."""
import sys, json, itertools, time
from multiprocessing import Pool
from twopt import *
ST, SEED = [int(a) for a in sys.argv[1:3]] if len(sys.argv) > 2 else (60, 3)


def simple(w):
    return sum(len(str(a)) for part in w[1:4] for a in part) + sum(len(str(a)) for p in w[4] for a in p)


def job(S):
    v, z = climb(S, ST, 1500, SEED)
    return S, v, (confirm2(S, z) if v > 0 else None)


def improve(S):
    """Shorter numbers, for the paper and for Lean."""
    b = None
    for seed in range(60):
        v, z = climb(S, 60, 3000, 1000 + seed, goal=0.03 if seed % 2 else 0.01)
        w = confirm2(S, z) if v > 0 else None
        if w and (b is None or simple(w) < simple(b)): b = w
    return b


if __name__ == "__main__":
    U = [i for i in range(N) if DIRS[i][0] != (0, 0)]; pos = {}
    at = [set(IDX[(tuple(a), tuple(b))] for a, b in r) for r in json.load(open("../catalog/atoms16.json"))]
    at += [{SW[i] for i in a} for a in at]
    with Pool(4) as pool:
        for m in range(1, 6):
            t = time.time(); P = [set(p) for p in pos] + [set(swset(p)) for p in pos]
            c = sorted({canon(s) for s in itertools.combinations(U, m)})
            c = [s for s in c if any(a <= set(s) for a in at) and not any(p <= set(s) for p in P)]
            r = pool.map(job, c, chunksize=8); new = {s: w for s, v, w in r if w}; pos.update(new)
            print(m, "reactions: tested", len(c), "bistable", len(new), "| largest value of the rest %.1e" % max([v for s, v, w in r if not w], default=0), round(time.time() - t, 1), "s", flush=True)
        keys = sorted(pos, key=lambda s: (len(s), s)); W = pool.map(improve, keys, chunksize=2)
    out = [dict(id=i, set=list(s), network=sname(s), k=[str(a) for a in w[1]], u=[str(a) for a in w[2]], d=[str(a) for a in w[3]],
                states=[[str(b) for b in a] for a in w[4]]) for i, (s, w) in enumerate(zip(keys, W), 1)]
    json.dump(out, open("../catalog/minimal.json", "w"), indent=0)
    print("minimal candidates", len(out), "sizes", [sum(len(s) == m for s in keys) for m in range(1, 6)], "longest witness", max(simple(w) for w in W))
