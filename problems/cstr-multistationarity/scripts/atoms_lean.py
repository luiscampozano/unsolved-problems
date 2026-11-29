"""Lean certificates (Multistationary) for every atom in catalog/atoms_z3.json, witnesses from Z3 models."""
import json, sys
from fractions import Fraction as F
sys.path.insert(0, "scripts")
import classify as C
orig = C.directed
C.directed = lambda net: [tuple(map(tuple, r)) for r in net["directed"]] if "directed" in net else orig(net)
import z3_unique3 as Z, z3_witness as W
IDX3 = {"A": 0, "B": 1, "C": 2}
def cx(s):
    s = s.strip()
    if s == "0": return ()
    out = []
    for t in s.split("+"):
        t = t.strip(); out += [IDX3[t[1]]] * 2 if t[0] == "2" else [IDX3[t]]
    return tuple(sorted(out))
def q(s):
    f = F(s); return f"({f.numerator}/{f.denominator} : ℚ)" if f.denominator != 1 else f"({f.numerator} : ℚ)"
def main(from_witnesses=False):
    SRC = __import__("os").environ.get("ATOMS_SRC", "catalog/atoms_z3.json")
    atoms = json.load(open(SRC)); atoms = atoms["atoms"] if isinstance(atoms, dict) else atoms
    thms, wits = [], {}
    for i, a in enumerate(atoms, 1):
        rx = [tuple(cx(t) for t in r.split("→")) for r in a.split(";")]
        n = 1 + max(j for r in rx for c in r for j in c)
        net = {"n": n, "directed": rx, "reactions": []}
        if from_witnesses: w = json.load(open(__import__("os").environ.get("ATOMS_WIT", "catalog/atoms_z3_witnesses.json")))[a]
        else:
            v, _, m = Z.query(net, 30000); assert v == "multistationary", a
            w = W.witness(net, m)
        wits[a] = w; th = w["theta"]; r = len(rx)
        vec = lambda y: [list(y).count(j) for j in range(n)]
        Lq = lambda v: "[" + ", ".join(q(s) for s in v) + "]"
        rxs = ", ".join(f"({vec(x)}, {vec(y)})" for x, y in rx)
        thms.append([f"/-- {a} (with all inflows and outflows). -/", f"theorem atom_{i} : Multistationary {n} [{rxs}] :=",
                     f"  ⟨{Lq(th[:r])}, {Lq(th[r:r+n])}, {Lq(th[r+n:])},", f"   {Lq(w['x'])}, {Lq(w['y'])}, by decide +kernel⟩", ""])
    json.dump(wits, open(__import__("os").environ.get("ATOMS_WIT", "catalog/atoms_z3_witnesses.json"), "w"), indent=1, ensure_ascii=False)
    chunks = [thms[i:i + 140] for i in range(0, len(thms), 140)]
    for c, ch in enumerate(chunks, 1):
        head = ["import CSTR.Basic", "", "/-!", f"# Atoms of multistationarity, part {c}", "",
                "Every network obtained by deleting one directed reaction or one species is monostationary",
                "(decided by Z3, `catalog/atoms_z3.json`); multistationarity is certified here.", "-/", "",
                f"namespace CSTR.{__import__('os').environ.get('ATOMS_PREFIX', 'Atoms')}{c}", "", "open CSTR", ""]
        open(f"lean/CSTR/{__import__('os').environ.get('ATOMS_PREFIX', 'Atoms')}{c}.lean", "w").write("\n".join(head + [l for t in ch for l in t] + [f"end CSTR.{__import__('os').environ.get('ATOMS_PREFIX', 'Atoms')}{c}"]) + "\n")
    print(len(thms), "theorems in", len(chunks), "files")


if __name__ == "__main__":
    main(from_witnesses="--from-witnesses" in sys.argv)
