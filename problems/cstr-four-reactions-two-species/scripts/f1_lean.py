"""F1: write the Lean witness files from catalog/f1_witnesses.json, one theorem per network.

lean/CSTR/W<r>_<j>.lean : reversible networks with r reactions; lean/CSTR/AtomsDir.lean : the 16 directed atoms;
lean/CSTR/Witnesses.lean : imports all of them.  Statement: NondegMultistationary (definitions copied from the previous
paper); Multistationary follows by NondegMultistationary.toMultistationary (Nondeg.lean).
Usage: f1_lean.py [theorems per module]"""
import glob, json, os, sys
from fractions import Fraction as F
sys.path.insert(0, "scripts")
import classify as C
from f1_coverage import mask
from f0_classify import tup
NAME = {(): "0", (0,): "A", (1,): "B", (0, 0): "2A", (0, 1): "A + B", (1, 1): "2B"}
PER = int(sys.argv[1]) if len(sys.argv) > 1 else 150
q = lambda s: (lambda f: f"({f.numerator}/{f.denominator} : ℚ)" if f.denominator != 1 else f"({f.numerator} : ℚ)")(F(s))
L = lambda v: "[" + ", ".join(map(q, v)) + "]"
data = json.load(open("catalog/f1_witnesses.json"))
for f in glob.glob("lean/CSTR/W[0-9]*.lean"): os.remove(f)

def theorem(e):
    rx = C.directed(e); nk = len(rx); w = e["witness"]; th = w["theta"]
    if e["kind"] == "rev":
        nm, doc = f"net_{e['r']}_{e['id']}", f"Network {e['r']}.{e['id']}: " + " ; ".join(f"{NAME[tuple(a)]} ⇄ {NAME[tuple(b)]}" for a, b in e["reactions"])
    else: nm, doc = f"atom_{e['id']}", f"Atom {e['id']}: " + " ; ".join(f"{NAME[a]} → {NAME[b]}" for a, b in rx)
    rxs = ", ".join(f"({C.counts(a, 2)}, {C.counts(b, 2)})" for a, b in rx)
    return (f"/-- {doc}. -/\ntheorem {nm} : NondegMultistationary 2 [{rxs}] :=\n"
            f"  ⟨{L(th[:nk])}, {L(th[nk:nk+2])}, {L(th[nk+2:])},\n   {L(w['x'])}, {L(w['y'])}, by decide +kernel⟩\n")

def write(mod, title, es):
    ns = "CSTR." + mod
    open(f"lean/CSTR/{mod}.lean", "w").write(f"import CSTR.Nondeg\n\n/-!\n# {title}\n\nEach theorem gives explicit positive rate constants and two different positive steady states,\n"
        f"both nondegenerate, checked by the Lean kernel (scripts/f1_lean.py, catalog/f1_witnesses.json).\n-/\n\nnamespace {ns}\n\n" + "\n".join(map(theorem, es)) + f"\nend {ns}\n")
    return mod

mods = [write("AtomsDir", "The 16 atoms on two species (directed reactions) are multistationary", [e for e in data if e["kind"] == "atom"])]
for r in range(2, 14):
    es = [e for e in data if e["kind"] == "rev" and e["r"] == r]
    es.sort(key=lambda e: mask(tup(e)))         # same order as CSTR.Coverage.reps
    per = min(PER, max(40, PER * 6 // r))       # longer networks, fewer per module
    for j in range(0, len(es), per): mods.append(write(f"W{r}_{j // per + 1}", f"Multistationary networks: two species, {r} reversible reactions", es[j:j + per]))
open("lean/CSTR/Witnesses.lean", "w").write("".join(f"import CSTR.{m}\n" for m in mods))
print("modules", len(mods), "theorems", len(data))
