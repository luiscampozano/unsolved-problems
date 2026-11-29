"""Decide the still-open sub-networks of the atom search with the flux encoding + Fourier-Motzkin +
Yices procedure of flux_combo.py (pairs made consecutive first). For each open sign case: every
combination of two reversible pairs (q1 leaves closed by q2 restricted to the region) is tried."""
import ast, itertools, json, sys
sys.path.insert(0, "scripts")
import classify as C
orig = C.directed
C.directed = lambda net: [tuple(map(tuple, r)) for r in net["directed"]] if "directed" in net else orig(net)
import flux_combo as FC
d = json.load(open("catalog/atoms_undecided_certs_0.json"))
out = {}
for k, v in d.items():
    if v["verdict"] != "open": continue
    net = {"n": 3, "directed": [tuple(map(tuple, r)) for r in v["directed_order"]], "reactions": []}
    R = net["directed"]; pairs = [q for q in range(0, len(R) - 1, 2) if R[q + 1] == (R[q][1], R[q][0])]
    res = {}
    for p, c in v["certificates"].items():
        if c is not None: continue
        pat = tuple(int(t) for t in p.strip("()").split(","))
        verdict = "unknown"
        if 0 in pat or not pairs: res[p] = "unsupported"; continue
        for q1, q2 in itertools.permutations(pairs, 2) if len(pairs) > 1 else [(pairs[0], pairs[0])]:
            ok = True
            for gs1 in (1, -1, 0):
                if gs1 == 0:
                    ok &= FC.g0(net, pat, q1, [], [], 60) == "unsat"; continue
                for lv, (Ys, K, r2, sd) in enumerate(FC.leaves_of(net, pat, q1, gs1, [], [])):
                    vv = FC.run_leaf(Ys, K, r2, sd, 30)
                    if vv == "unsat": continue
                    if vv == "sat": ok = False; verdict = "SAT-leaf"; break
                    sub = True
                    for gs2 in (1, -1, 0):
                        if gs2 == 0: sub &= FC.g0(net, pat, q2, sd[0], sd[1], 60) == "unsat"; continue
                        for Ys2, K2, r22, sd2 in FC.leaves_of(net, pat, q2, gs2, sd[0], sd[1]):
                            sub &= FC.run_leaf(Ys2, K2, r22, sd2, 60) == "unsat"
                    ok &= sub
                if not ok: break
            if ok: verdict = f"unsat (pairs {q1},{q2})"; break
        res[p] = verdict
    out[k] = res; print(k[:60], res, flush=True)
    json.dump(out, open("catalog/atoms_flux_decide.json", "w"), indent=1)
