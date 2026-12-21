"""F1: own exact nondegenerate witness for every multistationary network on two species.

(a) every reversible network with r = 2..13 reactions (up to A<->B) that contains one of the 13 minimal ones;
(b) the 16 atoms with directed reactions (here also x_i != y_i in both species, for the inheritance theorem of F3).
Ids: position in enumerate_r.enumerate_rn(r, 2) (r = 4: the ids of networks_r4_n2.json).
Output: catalog/f1_witnesses.json.  Usage: f1_witnesses.py [workers]"""
import itertools, json, random, sys, warnings
from collections import Counter
from multiprocessing import Pool
sys.path.insert(0, "scripts"); warnings.filterwarnings("ignore")
import classify as C
from enumerate_r import enumerate_rn
from f0_classify import OLD, canon, show, tup
SMALL = C.rand_pt
import retry_undecided
WIDE = C.rand_pt

def minimal13():
    ms = {canon(tup(e)) for f in ("classification.json", "classification_r3_n2.json") for e in json.load(open(OLD + f))
          if e["n"] == 2 and e["status"] == "multistationary"}
    return {m for m in ms if not any(canon(s) in ms for k in range(1, len(m)) for s in itertools.combinations(m, k))}

def work(job):
    net, both = job
    for seed in range(40):
        for f, tries in ((SMALL, 300), (WIDE, 300)):
            C.rand_pt = f
            w = C.find_witness(net, random.Random(1000 * seed + net["id"]), tries=tries)
            if w and (not both or all(a != b for a, b in zip(w["x"], w["y"]))): return {**net, "witness": w}
    return {**net, "witness": None}

if __name__ == "__main__":
    M = minimal13(); print("minimal reversible", Counter(map(len, M)))
    jobs, tot = [], {}
    for r in range(1, 14):
        for i, n in enumerate(enumerate_rn(r, 2)):
            rs = tup(n); tot[r] = tot.get(r, 0) + 1
            if any(canon(s) in M for k in (2, 3) for s in itertools.combinations(rs, k)):
                jobs.append(({"kind": "rev", "r": r, "id": i, "n": 2, "reactions": n["reactions"]}, False))
    V = {"0": [], "A": [0], "B": [1], "2A": [0, 0], "A+B": [0, 1], "2B": [1, 1]}
    for i, a in enumerate(json.load(open("catalog/f0_maximal.json"))["atoms"]):
        d = [[V[c.strip()] for c in q.split("→")] for q in a.split(";")]
        jobs.append(({"kind": "atom", "r": len(d), "id": i, "n": 2, "reactions": [], "directed": d, "name": a}, True))
    with Pool(int(sys.argv[1]) if len(sys.argv) > 1 else 4) as p: out = p.map(work, jobs, chunksize=8)
    c = Counter((o["kind"], o["r"]) for o in out if o["witness"])
    print("networks", tot); print("witnesses", sorted(c.items()), "total", sum(c.values()), "missing", [(o["kind"], o["r"], o["id"]) for o in out if not o["witness"]])
    json.dump(out, open("catalog/f1_witnesses.json", "w"), ensure_ascii=False)
