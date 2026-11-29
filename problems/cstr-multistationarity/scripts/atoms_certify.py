"""Decide the sub-networks left undecided in the atom search without solvers: for each sign case a
certificate of infeasibility (cert_k, then a split); if a case resists, look for an exact
two-steady-state witness by LP over sampled second states (detsign_search.exact_at).
Output: catalog/atoms_undecided_certs.json"""
import ast, json, sys, time, random
from fractions import Fraction as F
sys.path.insert(0, "scripts")
import classify as C
orig = C.directed
C.directed = lambda net: [tuple(map(tuple, r)) for r in net["directed"]] if "directed" in net else orig(net)
import cert_k as CK, cert_fluxm as CM, detsign_search as D
from z3_split import patterns
memo = json.load(open("catalog/atoms_memo.json"))
unk = sorted(k for k, v in memo.items() if v not in ("multistationary", "unique"))
part, nparts = int(sys.argv[1]), int(sys.argv[2]); unk = unk[part::nparts]
import os, cert_flux as CF
prev = {}
for f_ in ("catalog/atoms_undecided_certs_0.json",):
    if os.path.exists(f_): prev.update(json.load(open(f_)))
out = {k: v for k, v in prev.items() if v["verdict"] == "unique"}; rng = random.Random(1)
def pair_order(rx):
    """Put reverse pairs next to each other (a->b immediately followed by b->a); same network."""
    rx = list(rx); outl = []; used = set()
    for i, (a, b) in enumerate(rx):
        if i in used: continue
        j = next((j for j in range(len(rx)) if j not in used and j != i and rx[j] == (b, a)), None)
        if j is not None: outl += [rx[i], rx[j]]; used |= {i, j}
    outl += [rx[i] for i in range(len(rx)) if i not in used]
    return outl
for key in unk:
    if key in out: continue
    n, c = ast.literal_eval(key)
    net = {"n": n, "directed": pair_order([tuple(map(tuple, r)) for r in c]), "reactions": []}
    certs = {}; verdict = "unique"; wit = None
    for pat in patterns(n):
        cert = None
        for Dg in range(0, 4):
            cert = CK.find(net, pat, Dg)
            if cert: break
        if not cert: cert = CM.certify_split(net, pat, 3, budget=120)
        if not cert:
            R = C.directed(net); pairs = [q for q in range(0, len(R) - 1, 2) if R[q + 1] == (R[q][1], R[q][0])]
            if pairs: cert = CF.certify_case(net, pat, 4, pairs, budget=120)
        if not cert and len([q for q in range(0, len(C.directed(net)) - 1, 2) if C.directed(net)[q + 1] == (C.directed(net)[q][1], C.directed(net)[q][0])]) >= 2:
            cert = CM.certify_case(net, pat, 3, budget=200)
        certs[str(pat)] = cert
        if not cert: verdict = "open"
    if verdict == "open":
        for _ in range(4000):
            y = [F(rng.randint(1, 40), rng.randint(1, 40)) for _ in range(n)]
            if y == [F(1)] * n: continue
            w = D.exact_at(net, [F(1)] * n, y)
            if w: wit = w; verdict = "multistationary"; break
    out[key] = {"verdict": verdict, "certificates": certs, "witness": wit, "directed_order": [list(map(list, r)) for r in net["directed"]]}
    json.dump(out, open(f"catalog/atoms_undecided_certs_{part}.json", "w"), indent=1)
    print(key[:70], verdict, flush=True)
