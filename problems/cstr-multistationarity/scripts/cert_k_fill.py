"""Fill missing certificates in a *_certk.json file by raising the multiplier degree.
Usage: cert_k_fill.py <classification.json> <certk.json> <Dmin> <Dmax> [time_per_case_s]"""
import json, sys, time, multiprocessing as mp
sys.path.insert(0, "scripts")
def work(args):
    e, pat, D = args
    import cert_k as CK
    return CK.find(e, pat, D)
if __name__ == "__main__":
    src, cf, Dmin, Dmax = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    cap = float(sys.argv[5]) if len(sys.argv) > 5 else 300
    nets = {str(e["id"]): e for e in json.load(open(src))}
    certs = json.load(open(cf))
    todo = [(i, p) for i, v in certs.items() for p, c in v.items() if c is None]
    print("missing cases:", len(todo), flush=True)
    for i, p in todo:
        pat = tuple(int(t) for t in p.strip("()").split(",") if t.strip())
        got = None
        for D in range(Dmin, Dmax + 1):
            with mp.Pool(1) as pool:
                r = pool.apply_async(work, ((nets[i], pat, D),))
                try: got = r.get(timeout=cap)
                except mp.TimeoutError: got = None; print(i, p, "D", D, "timeout", flush=True); break
            if got: break
        certs[i][p] = got
        json.dump(certs, open(cf, "w"), indent=1)
        print(i, p, "OK D=%d" % got["D"] if got else "still missing", flush=True)
    miss = sum(c is None for v in certs.values() for c in v.values())
    print("DONE missing", miss, "of", sum(len(v) for v in certs.values()), flush=True)
