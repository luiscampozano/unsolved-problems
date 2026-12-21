"""Missing cases of f0_certs70.json: one split by the sign of h (cells h > 0 and h <= 0, the latter as a non-strict
generator), with squares, for simple h.  Usage: f0_split.py SECONDS D,KDEG ...   Output: catalog/f0_split.json"""
import json, signal, sys, time
from multiprocessing import Pool
import sympy as sp
sys.path.insert(0, "scripts")
import cert_kk2 as KK
from f0_certs70 import stop
y0, y1 = sp.symbols("y0:2", positive=True)
H = {"(-1, 1)": [y0*y1 - 1, y0 + y1 - 2, y0**2*y1 - 1, y0*y1**2 - 1, 2*y0 + y1 - 3, y0 + 2*y1 - 3],
     "(-1, -1)": [y0 - y1, y0**2 - y1, y1**2 - y0, y0*y1 - y0**2 + 0, y0 + y1 - 1, 2*y0 - 1 - y1, 2*y1 - 1 - y0]}
SQ = {"(-1, 1)": [y0*y1 - 1, y0 + y1 - 2], "(-1, -1)": [y0 - y1]}
def job(a):
    i, net, p, h, D, kd, lim = a; r = []
    signal.signal(signal.SIGALRM, stop)
    for g in (dict(HG=[h]), dict(NG=[-h])):
        signal.alarm(lim)
        try: r.append(KK.find(net, eval(p), D, kd, SQ=SQ[p], **g))
        except TimeoutError: r.append(None)
        finally: signal.alarm(0)
        if not r[-1]: return i, p, str(h), None
    return i, p, str(h), r
if __name__ == "__main__":
    lim = int(sys.argv[1]); nets = {str(e["id"]): e for e in json.load(open("catalog/f0_classification.json"))}
    miss = {(i, p) for i, r in json.load(open("catalog/f0_certs70.json")).items() for p, c in r.items() if not c}; out = {}
    for D, kd in [map(int, s.split(",")) for s in sys.argv[2:]]:
        t = time.time(); js = [(i, nets[i], p, h, D, kd, lim) for i, p in sorted(miss) if f"{i} {p}" not in out for h in H[p]]
        with Pool(4) as pool:
            for i, p, h, r in pool.imap_unordered(job, js):
                if r and f"{i} {p}" not in out: out[f"{i} {p}"] = {"h": h, "D": D, "kd": kd, "cells": r}
        print("D", D, "kd", kd, "closed", len(out), "of", len(miss), f"{time.time()-t:.0f}s", flush=True)
        json.dump(out, open("catalog/f0_split.json", "w"))
    print("still open:", sorted(f"{i} {p}" for i, p in miss if f"{i} {p}" not in out)); print({k: (v["h"], v["D"], v["kd"]) for k, v in out.items()})
