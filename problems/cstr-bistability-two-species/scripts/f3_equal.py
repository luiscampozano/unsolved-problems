"""Phase 3 (extra). Witnesses with equal removal constants d1 = d2 for every minimal network.  Writes catalog/equal.json."""
import json
from multiprocessing import Pool
import twopt
from twopt import *


def job(S):
    b = None
    for seed in range(12):
        for j in range(len(S)):
            twopt._L.set_eq(j); v, z = climb(S, 40, 2000, 50 + seed, goal=0.02); twopt._L.set_eq(-1)
            if v <= 0: continue
            for den in (10**6, 1000, 100, 30, 10, 5, 3, 2, 1):
                p, q = (Q(1), Q(1)), (rat(math.exp(z[0]), den), rat(math.exp(z[1]), den))
                k = [rat(math.exp(a), den) for a in z[2:]]
                if 1 in q or not all(k) or not all(q): break
                w = [(mono(DIRS[r][0], *q) - 1) * (Q(DIRS[r][1][0] - DIRS[r][0][0]) / (q[0] - 1) - Q(DIRS[r][1][1] - DIRS[r][0][1]) / (q[1] - 1)) for r in S]
                if w[j] == 0: continue
                k[j] = -sum(a * c for i, (a, c) in enumerate(zip(w, k)) if i != j) / w[j]
                if k[j] <= 0: continue
                u, d = flows(S, k, p, q)
                if d[0] == d[1] and check(S, k, u, d, [p, q]):
                    n = sum(len(str(a)) for a in k + u + d + list(q))
                    if b is None or n < b[0]: b = (n, k, u, d, [p, q])
    return b


if __name__ == "__main__":
    M = json.load(open("../catalog/minimal.json"))
    with Pool(4) as pool: r = pool.map(job, [w["set"] for w in M], chunksize=2)
    out = [dict(id=m["id"], set=m["set"], k=[str(a) for a in w[1]], u=[str(a) for a in w[2]], d=[str(a) for a in w[3]], states=[[str(a) for a in p] for p in w[4]]) for m, w in zip(M, r) if w]
    json.dump(out, open("../catalog/equal.json", "w"), indent=0)
    print("minimal networks", len(M), "| with a witness d1 = d2:", len(out), "| missing", [m["id"] for m, w in zip(M, r) if not w])
