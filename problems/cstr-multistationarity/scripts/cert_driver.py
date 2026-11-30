"""Certificates for every sign case of every network decided 'at most one steady state' by
solvers. Per case: polynomial-multiplier Farkas certificate (cert_k) with D <= Dk, else flux
certificate (cert_flux) with D <= Df. Resumable; saves after each network.
Usage: cert_driver.py <classification.json> <out.json> <Dk> <Df> [ids...]"""
import json, sys, time
sys.path.insert(0, "scripts")
import cert_k as CK, cert_flux as CF, cert_fluxm as CM, classify as C
from z3_split import patterns
if __name__ == "__main__":
    src, out, Dk, Df = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    data = json.load(open(src))
    z = {}
    try: z = json.load(open("catalog/z3_r3_n3.json")) if "r3_n3" in src else json.load(open("catalog/z3_r2.json")) if src.endswith("classification.json") else {}
    except FileNotFoundError: pass
    nets = [e for e in data if e["status"] == "undecided" and (not z or z.get(str(e["id"]), {}).get("z3") == "unique")]
    if len(sys.argv) > 5:   # ids given explicitly: take them even without a stored solver verdict
        want = set(sys.argv[5:]); nets = [e for e in data if str(e["id"]) in want]
    try: res = json.load(open(out))
    except FileNotFoundError: res = {}
    t0 = time.time()
    for e in nets:
        i = str(e["id"])
        if i in res and all(v is not None for v in res[i].values()): continue
        cur = res.get(i, {})
        for pat in patterns(e["n"]):
            if cur.get(str(pat)) or str(pat) in __import__("os").environ.get("SKIP_PATS", "").split(";"): continue
            c = None
            for D in range(Dk + 1):
                c = CK.find(e, pat, D)
                if c: break
            if not c: c = CM.certify_split(e, pat, Df, budget=200)
            if not c:
                R = C.directed(e); c = CF.certify_case(e, pat, Df, [q for q in range(0, len(R) - 1, 2) if R[q + 1] == (R[q][1], R[q][0])], budget=120)
            if not c: c = CM.certify_case(e, pat, Df, budget=200)
            cur[str(pat)] = c
            res[i] = cur; json.dump(res, open(out, "w"), indent=1)   # save after every case
        res[i] = cur; json.dump(res, open(out, "w"), indent=1)
        miss = sum(v is None for v in cur.values())
        print(i, "missing" if miss else "ok", miss, f"{time.time()-t0:.0f}s", flush=True)
    tot = sum(len(v) for v in res.values()); miss = sum(v is None for vv in res.values() for v in vv.values())
    print("DONE networks", len(res), "cases", tot, "missing", miss, flush=True)
