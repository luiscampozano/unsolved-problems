"""Write Lean certificates for every network classified "multistationary".

lean/CSTR/Basic.lean defines a fully open CFSTR with mass-action kinetics and the property
`Multistationary`; lean/CSTR/Catalog2.lean proves it for each network, with the exact
rational witness found by classify.py.  The kernel checks the arithmetic (decide +kernel).
"""
import json, os
from fractions import Fraction as F

BASIC = r'''import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Fully open CFSTRs with mass-action kinetics

A network on `n` species is a list of directed reactions `(a, b)`, each complex given by its
vector of stoichiometric coefficients (a list of length `n`).  The fully open CFSTR adds the
inflow `0 → Xᵢ` (rate `uᵢ`) and the outflow `Xᵢ → 0` (rate `dᵢ xᵢ`) for every species, so

  dxᵢ/dt = uᵢ - dᵢ xᵢ + Σᵣ kᵣ x^aᵣ (bᵣ,ᵢ - aᵣ,ᵢ).

A network is *multistationary* if, for some positive rate constants, it has two different
positive steady states.
-/

namespace CSTR

/-- `x ^ a = ∏ᵢ xᵢ ^ aᵢ`. -/
def mono (x : List ℚ) (a : List ℕ) : ℚ := (List.zipWith (fun xi ai => xi ^ ai) x a).prod

/-- Species `i` of the right-hand side, from the reactions paired with their rate constants. -/
def rate (x : List ℚ) (i : ℕ) : List ((List ℕ × List ℕ) × ℚ) → ℚ
  | [] => 0
  | ((a, b), k) :: rs => k * mono x a * (((b.getD i 0 : ℕ) : ℚ) - ((a.getD i 0 : ℕ) : ℚ)) + rate x i rs

/-- The mass-action vector field of the fully open CFSTR. -/
def rhs (n : ℕ) (rx : List (List ℕ × List ℕ)) (k u d x : List ℚ) : List ℚ :=
  (List.range n).map fun i => u.getD i 0 - d.getD i 0 * x.getD i 0 + rate x i (rx.zip k)

/-- All entries positive, and as many as expected. -/
def Pos (m : ℕ) (v : List ℚ) : Prop := v.length = m ∧ ∀ t ∈ v, 0 < t

instance (m : ℕ) (v : List ℚ) : Decidable (Pos m v) := by unfold Pos; infer_instance

/-- Two different positive steady states for some positive rate constants. -/
def Multistationary (n : ℕ) (rx : List (List ℕ × List ℕ)) : Prop :=
  ∃ k u d x y : List ℚ, Pos rx.length k ∧ Pos n u ∧ Pos n d ∧ Pos n x ∧ Pos n y ∧ x ≠ y ∧
    rhs n rx k u d x = List.replicate n 0 ∧ rhs n rx k u d y = List.replicate n 0

end CSTR
'''

def vec(y, n):
    v = [0] * n
    for i in y:
        v[i] += 1
    return v

def lean_q(s):
    f = F(s)
    return f"({f.numerator}/{f.denominator} : ℚ)" if f.denominator != 1 else f"({f.numerator} : ℚ)"

def fmt(y):
    from collections import Counter
    if not y:
        return "0"
    c = Counter(y)
    return " + ".join((str(v) if v > 1 else "") + "ABCDEFGH"[k] for k, v in sorted(c.items()))

def main(src="catalog/classification.json", dst="lean/CSTR/Catalog2.lean", ns="CSTR.Catalog2", title="Multistationary bimolecular reversible two-reaction networks", letters="ABCDEFGH"):
    data = json.load(open(src))
    os.makedirs("lean/CSTR", exist_ok=True)
    open("lean/CSTR/Basic.lean", "w").write(BASIC)
    out = ["import CSTR.Basic", "", "/-!", "# " + title,
           "", "Each theorem gives explicit rate constants and two different positive steady states,",
           "checked by the Lean kernel.  Catalog ids refer to catalog/classification.json.", "-/", "",
           "namespace " + ns, ""]
    for r in data:
        if r["status"] != "multistationary":
            continue
        n, w = r["n"], r["witness"]
        rx = []
        for a, b in r["reactions"]:
            rx += [(a, b), (b, a)]
        nk = len(rx)
        th = w["theta"]
        k, u, d = th[:nk], th[nk:nk + n], th[nk + n:]
        tag = "" if not r.get("inherited", True) is False else " New: no embedded two-reaction network is multistationary."
        name = " ; ".join(f"{fmt(a)} ⇄ {fmt(b)}" for a, b in r["reactions"])
        rxs = ", ".join(f"({vec(a, n)}, {vec(b, n)})" for a, b in rx)
        L = lambda v: "[" + ", ".join(lean_q(s) for s in v) + "]"
        out += [f"/-- Network {r['id']}: {name}.{tag} -/",
                f"theorem net_{r['id']} : Multistationary {n} [{rxs}] :=",
                f"  ⟨{L(k)}, {L(u)}, {L(d)},",
                f"   {L(w['x'])}, {L(w['y'])}, by decide +kernel⟩", ""]
    out.append("end " + ns)
    open(dst, "w").write("\n".join(out) + "\n")

if __name__ == "__main__":
    import sys
    if len(sys.argv) > 1:
        main(sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4])
    else:
        main()
