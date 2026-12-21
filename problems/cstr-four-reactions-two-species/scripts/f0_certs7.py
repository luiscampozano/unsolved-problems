"""Exact Farkas certificates (cert_k) for the maximal reversible atom-free networks; valid for k >= 0 because every
certificate contains a strictly positive row term.  Usage: f0_certs7.py D [cases already solved are skipped]"""
import json, os, sys, time
from multiprocessing import Pool
sys.path.insert(0, "scripts")
import cert_k as K
from z3_split import patterns
V = {"0": (), "A": (0,), "B": (1,), "2A": (0, 0), "A+B": (0, 1), "2B": (1, 1)}
NETS = ("0-2A 0-A+B 0-2B A-B 2A-A+B 2A-2B A+B-2B", "0-2A 0-2B A-2A 2A-A+B 2A-2B A+B-2B B-2B", "0-2A 0-A+B 0-2B A-A+B A-B 2A-B",
        "0-2A 0-A+B 0-2B A-A+B A-B A+B-B", "0-2A 0-A+B 0-2B A-B A-2B 2A-B", "0-2A 0-2B A-2A A-A+B A-B 2A-B", "0-2A 0-2B A-2A A-A+B A-B B-2B")
OUT = "catalog/f0_certs7.json"
def job(a):
    n, p, D = a; t = time.time()
    c = K.find({"n": 2, "reactions": [[V[u], V[v]] for u, v in (q.split("-") for q in n.split())]}, p, D)
    return n, str(p), c, round(time.time() - t, 1)
if __name__ == "__main__":
    out = json.load(open(OUT)) if os.path.exists(OUT) else {}
    todo = [(n, p, D) for D in map(int, sys.argv[1:]) for n in NETS for p in patterns(2)]
    with Pool(4) as pool:
        for D in map(int, sys.argv[1:]):
            js = [j for j in todo if j[2] == D and not out.get(j[0], {}).get(str(j[1]))]
            for n, p, c, t in pool.imap_unordered(job, js):
                out.setdefault(n, {})[p] = c; print("D", D, n, p, len(c["terms"]) if c else None, t, flush=True)
    json.dump(out, open(OUT, "w"), indent=1)
    print("solved", sum(bool(c) for r in out.values() for c in r.values()), "of", 28)
