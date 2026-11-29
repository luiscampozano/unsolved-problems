"""Fill null sign cases with cert_kk certificates (multipliers with up to KDEG rate constants).
Usage: kk_missing.py <classification.json> <certs_in.json> <certs_out.json> [KDEG] [Dmax] [ids...]
Resumable on certs_out."""
import json, os, sys, time
sys.path.insert(0, "scripts")
import cert_kk as KK
src, cin, cout = sys.argv[1:4]
KDEG = int(sys.argv[4]) if len(sys.argv) > 4 else 2
Dmax = int(sys.argv[5]) if len(sys.argv) > 5 else 4
only = set(sys.argv[6:])
nets = {str(e["id"]): e for e in json.load(open(src))}
certs = json.load(open(cin))
if os.path.exists(cout):
    for i, cs in json.load(open(cout)).items():
        for p, c in cs.items():
            if c is not None and i in certs: certs[i][p] = c
for i, cs in certs.items():
    if only and i not in only: continue
    for p, c in cs.items():
        if c is not None: continue
        t = time.time(); res = None
        order = [(D, kd) for kd in range(1, KDEG + 1) for D in range(0, Dmax + 1)]
        order.sort(key=lambda t: (t[0] + 2 * t[1], t[1]))   # cheap LPs first
        for D, kd in order:
            if True:
                res = KK.find(nets[i], tuple(json.loads(p.replace("(", "[").replace(")", "]").replace(",]", "]"))), D, kd)
                if res: break
        certs[i][p] = res
        print(i, p, f"kk D={res['D']}" if res else "FAIL", f"{time.time()-t:.0f}s", flush=True)
        json.dump(certs, open(cout, "w"))
json.dump(certs, open(cout, "w"))
