import Mathlib.Data.Rat.Defs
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
