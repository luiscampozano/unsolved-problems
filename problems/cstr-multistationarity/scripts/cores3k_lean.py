"""Lean certificates for the irreversible three-reaction minimal cores of the 261 non-inherited
three-species networks (catalog/cores_r3_n3.json)."""
import json, random, sys, collections
sys.path.insert(0, 'scripts')
import classify as C
from fractions import Fraction as F
orig = C.directed
C.directed = lambda net: net["directed"] if "directed" in net else orig(net)
IDX = {"A": 0, "B": 1, "C": 2}
def cx(s):
    s = s.strip()
    if s == "0": return ()
    out = []
    for t in s.split("+"):
        t = t.strip()
        out += [IDX[t[1]]] * 2 if t[0] == "2" else [IDX[t]]
    return tuple(sorted(out))
def vec(y):
    v = [0, 0, 0]
    for i in y: v[i] += 1
    return v
def q(s):
    f = F(s)
    return f"({f.numerator}/{f.denominator} : ℚ)" if f.denominator != 1 else f"({f.numerator} : ℚ)"
cores = [c for c in json.load(open("catalog/cores_r3_n3.json")) if c["directed_reactions"] == int(sys.argv[1])]
rng = random.Random(5)
thms, wit, fail = [], {}, []
for i, c in enumerate(cores, 1):
    rx = [tuple(cx(x) for x in r.split("→")) for r in c["core"].split(";")]
    net = {"n": 3, "directed": rx, "reactions": []}
    w = C.find_witness(net, rng, tries=3000)
    if not w: fail.append(c["core"]); continue
    th = w["theta"]; r = len(rx); k, u, d = th[:r], th[r:r + 3], th[r + 3:]
    L = lambda v: "[" + ", ".join(q(s) for s in v) + "]"
    rxs = ", ".join(f"({vec(a)}, {vec(b)})" for a, b in rx)
    wit[c["core"]] = w
    thms.append([f"/-- {c['core']} (with all inflows and outflows). -/",
                 f"theorem core{sys.argv[1]}r_{i} : Multistationary 3 [{rxs}] :=",
                 f"  ⟨{L(k)}, {L(u)}, {L(d)},", f"   {L(w['x'])}, {L(w['y'])}, by decide +kernel⟩", ""])
head = ["import CSTR.Basic", "", "/-!", "# Minimal cores on three species with " + sys.argv[1] + " directed reactions", "",
        "Minimal multistationary sub-CFSTRs of the 261 non-inherited three-species networks",
        "(scripts/minimal_subcfstr.py; scripts/cores3_lean.py).", "-/", "", "namespace CSTR.Cores3R" + sys.argv[1], "", "open CSTR", ""]
open("lean/CSTR/Cores3R" + sys.argv[1] + ".lean", "w").write("\n".join(head + [l for t in thms for l in t] + ["end CSTR.Cores3R" + sys.argv[1]]) + "\n")
json.dump(wit, open("catalog/cores_r3_n3_witnesses_" + sys.argv[1] + ".json", "w"), indent=1, ensure_ascii=False)
print(len(cores), "cores;", len(thms), "certified;", "no witness:", fail)
