"""Exact certificates for every sign case of each of the 70 non-injective unique networks: those of f0_open.json, then
cert_kk2 at the levels given.  Usage: f0_certs70.py SECONDS_PER_CASE D,KDEG ...   Output: catalog/f0_certs70.json"""
import json, os, signal, sys, time
from multiprocessing import Pool
from collections import Counter
sys.path.insert(0, "scripts")
import cert_kk2 as KK
OUT = "catalog/f0_certs70.json"
def stop(*a): raise TimeoutError
def job(a):
    i, net, p, D, kd, lim = a; signal.signal(signal.SIGALRM, stop); signal.alarm(lim)
    try: c = KK.find(net, eval(p), D, kd)
    except TimeoutError: c = "timeout"
    finally: signal.alarm(0)
    return i, p, c
if __name__ == "__main__":
    lim = int(sys.argv[1]); nets = {str(e["id"]): e for e in json.load(open("catalog/f0_classification.json"))}
    out = json.load(open(OUT)) if os.path.exists(OUT) else {i: r["cert"] for i, r in json.load(open("catalog/f0_open.json")).items()}
    for D, kd in [map(int, s.split(",")) for s in sys.argv[2:]]:
        t = time.time(); todo = [(i, nets[i], p, D, kd, lim) for i, r in out.items() for p, c in r.items() if not c]; n = Counter()
        with Pool(4) as pool:
            for i, p, c in pool.imap_unordered(job, todo):
                n["found" if isinstance(c, dict) else str(c)] += 1
                if isinstance(c, dict): out[i][p] = c
        json.dump(out, open(OUT, "w")); print("D", D, "kd", kd, "cases tried", len(todo), dict(n), f"{time.time()-t:.0f}s", flush=True)
    miss = {i: [p for p, c in r.items() if not c] for i, r in out.items()}; miss = {i: m for i, m in miss.items() if m}
    print("networks fully certified", len(out) - len(miss), "of", len(out), "| missing cases", sum(map(len, miss.values())))
    for i, m in miss.items(): print("  ", i, nets[i]["name"], m)
    print("largest certificates (terms):", sorted((len(c["terms"]) for r in out.values() for c in r.values() if c), reverse=True)[:12])
