"""Remaining cases of f0_certs7.py with rate-constant multipliers (cert_kk2).  Usage: f0_certs7kk.py D,KDEG ..."""
import json, sys, time
from multiprocessing import Pool
sys.path.insert(0, "scripts")
import cert_kk2 as KK
from f0_certs7 import V, OUT
def job(a):
    n, p, D, kd = a; t = time.time()
    c = KK.find({"n": 2, "reactions": [[V[u], V[v]] for u, v in (q.split("-") for q in n.split())]}, eval(p), D, kd)
    return n, p, D, kd, c, round(time.time() - t, 1)
if __name__ == "__main__":
    out = json.load(open(OUT))
    with Pool(4) as pool:
        for D, kd in [map(int, s.split(",")) for s in sys.argv[1:]]:
            for n, p, D, kd, c, t in pool.imap_unordered(job, [(n, p, D, kd) for n, r in out.items() for p, c in r.items() if not c]):
                out[n][p] = c; print("D", D, "kd", kd, n, p, len(c["terms"]) if c else None, t, flush=True)
            json.dump(out, open(OUT, "w"), indent=1)
    print("solved", sum(bool(c) for r in out.values() for c in r.values()), "of", 28)
