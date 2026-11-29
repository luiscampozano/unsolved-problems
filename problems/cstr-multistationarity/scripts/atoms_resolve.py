"""Resolve sub-networks left 'unknown' by Z3 in atoms_complete.py: decide them with Yices on the
auxiliary-variable encoding (yices_case.formula), all sign cases, then update the memo.
Usage: atoms_resolve.py <timeout_per_case_s>"""
import ast, json, sys
sys.path.insert(0, "scripts")
import classify as C
orig = C.directed
C.directed = lambda net: [tuple(map(tuple, r)) for r in net["directed"]] if "directed" in net else orig(net)
import yices_case as Y
from z3_split import patterns
tmo = float(sys.argv[1]); part, nparts = int(sys.argv[2]), int(sys.argv[3])
memo = json.load(open("catalog/atoms_memo.json"))
unk = sorted(k for k, v in memo.items() if v not in ("multistationary", "unique"))[part::nparts]
print("unknown sub-networks:", len(unk), flush=True)
res = {}
for k in unk:
    n, c = ast.literal_eval(k)
    net = {"n": n, "directed": [tuple(map(tuple, r)) for r in c], "reactions": []}
    verdicts = [Y.yices(Y.formula(net, p, True), tmo) for p in patterns(n)]
    v = "multistationary" if "sat" in verdicts else "unique" if all(x == "unsat" for x in verdicts) else "unknown"
    res[k] = v; print(k[:80], v, flush=True)
    json.dump(res, open(f"catalog/atoms_resolved_{part}.json", "w"), indent=1)
json.dump(res, open(f"catalog/atoms_resolved_{part}.json", "w"), indent=1)
print("resolved:", {x: list(res.values()).count(x) for x in set(res.values())})
