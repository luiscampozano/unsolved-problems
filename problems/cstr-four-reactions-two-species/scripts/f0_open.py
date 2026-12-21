"""F0: preliminary decision of the 70 open networks.
(a) random + det-sign witness search (exact over Q); (b) Z3 on the sign cases (first steady state scaled
to (1,1)); (c) exact Farkas certificates cert_k up to degree DMAX per sign case.
Output: catalog/f0_open.json.  Usage: f0_open.py [workers] [DMAX] [z3 seconds]"""
import json, random, sys, time, warnings
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, "scripts"); warnings.filterwarnings("ignore")
import classify as C, retry_undecided, detsign_search as D, z3_unique3 as Z, cert_k as K
from z3_split import patterns
DMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 3
ZS = int(sys.argv[3]) if len(sys.argv) > 3 else 60

def work(e):
    t = time.time(); r = {"name": e["name"]}
    w = C.find_witness(e, random.Random(100 + e["id"]), tries=400)
    neg = None
    if not w: w, neg = D.search(e, np.random.default_rng(e["id"]), 40000)
    r["witness"], r["negative_det_seen"] = w, neg; r["t_wit"] = round(time.time() - t, 1)
    if w: return e["id"], r
    t = time.time(); v, cases, m = Z.query(e, ZS * 1000)
    r["z3"], r["z3_cases"], r["z3_model"] = v, cases, m; r["t_z3"] = round(time.time() - t, 1)
    if v != "multistationary":
        t = time.time(); r["cert"] = {}
        for p in patterns(2):
            c = None
            for d in range(DMAX + 1):
                c = K.find(e, p, d)
                if c: break
            r["cert"][str(p)] = c
        r["t_cert"] = round(time.time() - t, 1)
    return e["id"], r

if __name__ == "__main__":
    es = [e for e in json.load(open("catalog/f0_classification.json")) if e["class"] == "open"]
    out = {}
    with Pool(int(sys.argv[1])) as p:
        for i, r in p.imap_unordered(work, es):
            out[i] = r
            print(i, r["name"], "| WITNESS" if r["witness"] else "|", "neg", r["negative_det_seen"], r.get("z3"), r.get("z3_cases"),
                  {k: (v["D"] if v else None) for k, v in r.get("cert", {}).items()}, r["t_wit"], r.get("t_z3"), r.get("t_cert"), flush=True)
            json.dump(dict(sorted(out.items())), open("catalog/f0_open.json", "w"), indent=1, ensure_ascii=False)
