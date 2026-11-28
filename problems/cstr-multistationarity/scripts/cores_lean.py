"""Witnesses and Lean certificates for the minimal irreversible sub-CFSTRs (cores) of the four
new two-species three-reaction networks."""
import json, random, sys
sys.path.insert(0, 'scripts')
import classify as C
from fractions import Fraction as F

orig = C.directed
C.directed = lambda net: net["directed"] if "directed" in net else orig(net)
A, B = 0, 1
cores = {
    "core_92": [((A,), (A, A)), ((A,), (B,)), ((A, B), (A, A))],
    "core_93": [((A,), (A, A)), ((A,), (B,)), ((B, B), (A, A))],
    "core_94": [((A,), (A, A)), ((A,), (B,)), ((B, B), (A, B))],
    "core_109": [((A,), (A, A)), ((A, B), (A,)), ((A, B), (B,))],
}
rng = random.Random(3)
names = {"core_92": "A → 2A ; A → B ; A + B → 2A", "core_93": "A → 2A ; A → B ; 2B → 2A",
         "core_94": "A → 2A ; A → B ; 2B → A + B", "core_109": "A → 2A ; A + B → A ; A + B → B"}
out = ["import CSTR.Basic", "", "/-!", "# Minimal multistationary cores of the four new two-species networks", "",
       "Each core is an irreversible three-reaction network; no sub-network with one or two directed",
       "reactions is multistationary (scripts/minimal_subcfstr.py).", "-/", "", "namespace CSTR.Cores", "", "open CSTR", ""]
res = {}
def vec(y):
    v = [0, 0]
    for i in y:
        v[i] += 1
    return v
def q(s):
    f = F(s)
    return f"({f.numerator}/{f.denominator} : ℚ)" if f.denominator != 1 else f"({f.numerator} : ℚ)"
for name, rx in cores.items():
    net = {"n": 2, "directed": rx, "reactions": []}
    assert not C.jacobian_criterion(net)
    w = C.find_witness(net, rng, tries=3000)
    assert w, name
    res[name] = w
    th = w["theta"]; k, u, d = th[:3], th[3:5], th[5:]
    L = lambda v: "[" + ", ".join(q(s) for s in v) + "]"
    rxs = ", ".join(f"({vec(a)}, {vec(b)})" for a, b in rx)
    out += [f"/-- {names[name]} (with all inflows and outflows). Nondegenerate: det J = {w['detJx']} and {w['detJy']}. -/",
            f"theorem {name} : Multistationary 2 [{rxs}] :=",
            f"  ⟨{L(k)}, {L(u)}, {L(d)},", f"   {L(w['x'])}, {L(w['y'])}, by decide +kernel⟩", ""]
out.append("end CSTR.Cores")
open("lean/CSTR/Cores.lean", "w").write("\n".join(out) + "\n")
json.dump(res, open("catalog/cores_two_species.json", "w"), indent=1)
print("ok", list(res))
