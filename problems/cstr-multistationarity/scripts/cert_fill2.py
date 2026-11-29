"""Fill missing certificates: split by a monomial difference (cert_fluxm.certify_split), then
single-pair flux (cert_flux), then multi-pair flux (cert_fluxm.certify_case). Usage: cert_fill2.py <classification.json> <certk.json>"""
import json, sys, time
sys.path.insert(0, "scripts")
import cert_flux as CF, cert_fluxm as CM, classify as C
src, cf = sys.argv[1], sys.argv[2]
nets = {str(e["id"]): e for e in json.load(open(src))}
todo = [(i, p) for i, v in json.load(open(cf)).items() for p, c in v.items() if c is None]
print("missing", len(todo), flush=True)
for i, p in todo:
    pat = tuple(int(t) for t in p.strip("()").split(",") if t.strip())
    t = time.time(); R = C.directed(nets[i])
    c = CM.certify_split(nets[i], pat, 3, budget=240)
    if not c: c = CF.certify_case(nets[i], pat, 4, [q for q in range(0, len(R) - 1, 2) if R[q + 1] == (R[q][1], R[q][0])], budget=90)
    if not c: c = CM.certify_case(nets[i], pat, 3, budget=240)
    if c:
        certs = json.load(open(cf)); certs[i][p] = c; json.dump(certs, open(cf, "w"), indent=1)
    print(i, p, ("OK " + c["method"]) if c else "still missing", f"{time.time()-t:.0f}s", flush=True)
