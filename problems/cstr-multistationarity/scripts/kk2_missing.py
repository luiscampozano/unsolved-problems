"""Fill null sign cases with cert_kk2 (fast kk certificates, IPM LP).
Usage: kk2_missing.py <classification.json> <certs_in.json> <certs_out.json> <D,kd> [<D,kd> ...] -- [ids...]"""
import json, os, sys, time
sys.path.insert(0, "scripts")
os.environ.setdefault("KKLP", "highs-ipm")
import cert_kk2 as KK
args = sys.argv[1:]; ids = []
if "--" in args: k = args.index("--"); ids = args[k + 1:]; args = args[:k]
src, cin, cout = args[:3]; order = [tuple(map(int, s.split(","))) for s in args[3:]]
nets = {str(e["id"]): e for e in json.load(open(src))}
certs = json.load(open(cin))
if os.path.exists(cout):
    for i, cs in json.load(open(cout)).items():
        for p, c in cs.items():
            if c is not None and i in certs: certs[i][p] = c
for i, cs in certs.items():
    if ids and i not in ids: continue
    for p, c in cs.items():
        if c is not None: continue
        t = time.time(); res = None
        pat = tuple(int(v) for v in p.strip("()").split(",") if v.strip())
        for D, kd in order:
            try: res = KK.find(nets[i], pat, D, kd)
            except Exception as e: print(i, p, "error", e, flush=True); res = None
            if res: break
        certs[i][p] = res
        print(i, p, f"kk2 D={res['D']}" if res else "FAIL", f"{time.time()-t:.0f}s", flush=True)
        json.dump(certs, open(cout, "w"))
json.dump(certs, open(cout, "w"))
