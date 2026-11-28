"""Exact check of the Z3 'NOT an atom' verdicts: for each such core, take the sub-network (one
directed reaction deleted) that Z3 called multistationary, get Z3's model, and build an exact
rational witness (classify.f_exact == 0 at both points, detJ != 0 at both)."""
import json, sys
from fractions import Fraction as F
sys.path.insert(0, "scripts")
import classify as C
orig = C.directed
C.directed = lambda net: [tuple(map(tuple, r)) for r in net["directed"]] if "directed" in net else orig(net)
import z3_unique3 as Z, detsign_search as D
from z3_atoms import cx, IDX
def ratapprox(s):
    s = s.rstrip("?")
    try: return F(s)
    except ValueError: return None
d = json.load(open("catalog/z3_atoms.json"))
ok = bad = 0; out = []
for x in d:
    if x["status"] != "NOT an atom": continue
    rx = [tuple(cx(t, IDX) for t in r.split("→")) for r in x["core"].split(";")]
    i = x["delete_reaction"].index("multistationary")
    sub = rx[:i] + rx[i + 1:]
    net = {"n": x["n"], "directed": sub, "reactions": []}
    v, _, m = Z.query(net, 20000)
    w = None
    if v == "multistationary":
        y = [ratapprox(m.get(f"y{j}", "1")) for j in range(x["n"])]
        if all(t is not None and t > 0 for t in y):
            w = D.exact_at(net, [F(1)] * x["n"], y)
    ok += bool(w); bad += not w
    out.append({"core": x["core"], "multistationary_subnetwork_deletes": i, "witness": w})
json.dump(out, open("catalog/nonatoms_witnesses.json", "w"), indent=1, ensure_ascii=False)
print("exact witness for sub-network:", ok, "| not verified:", bad)
