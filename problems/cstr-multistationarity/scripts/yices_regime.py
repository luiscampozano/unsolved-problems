"""Decide the hard sign case split into regimes of the dominant reversible pair (reactions 2, 3):
  I:  k2 + k3 <= M (k0 + k1 + k4 + k5)      II: k2 + k3 >= M (k0 + k1 + k4 + k5)
The two regimes cover the case. Usage: yices_regime.py <id> <M> <timeout_s> [I|II|both] [noaux]"""
import json, sys, time
sys.path.insert(0, "scripts")
import yices_case as Y
from z3_split import patterns
nets = {str(e["id"]): e for e in json.load(open("catalog/classification_r3_n3.json"))}
z = json.load(open("catalog/z3_r3_n3.json"))
i, M, tmo = sys.argv[1], sys.argv[2], float(sys.argv[3])
which = sys.argv[4] if len(sys.argv) > 4 else "both"
aux = "noaux" not in sys.argv
hard = [p for p, v in zip(patterns(3), z[i]["cases"]) if v != "unsat"]
for pat in hard:
    base = Y.formula(nets[i], pat, aux)
    for reg, a in (("I", f"(assert (<= (+ k2 k3) (* {M} (+ k0 k1 k4 k5))))"), ("II", f"(assert (>= (+ k2 k3) (* {M} (+ k0 k1 k4 k5))))")):
        if which not in ("both", reg): continue
        smt = base.replace("(check-sat)", a + "\n(check-sat)")
        t = time.time(); v = Y.yices(smt, tmo)
        print(i, pat, "regime", reg, "M", M, v, f"{time.time()-t:.1f}s", flush=True)
