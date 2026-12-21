import CSTR.Basic

/-!
# Nondegenerate multistationarity

The Jacobian of the fully open CFSTR field at `x`, written out exactly over `ℚ`:

  Jᵢⱼ = -dᵢ [i = j] + Σᵣ kᵣ ∂(x^aᵣ)/∂xⱼ (bᵣ,ᵢ - aᵣ,ᵢ),  with ∂(x^a)/∂xⱼ = aⱼ x^(a - eⱼ),

and its determinant by cofactor expansion along the first row. A network is *nondegenerately
multistationary* if it has two different positive steady states, for the same positive rate
constants, at both of which the Jacobian is invertible (the standard notion in the literature).
-/

namespace CSTR

/-- The exponent vector `a - eⱼ` (only used when `aⱼ ≥ 1`; when `aⱼ = 0` it is multiplied by 0). -/
def lower (a : List ℕ) (j : ℕ) : List ℕ := a.mapIdx fun i t => if i = j then t - 1 else t

/-- `∂(x^a)/∂xⱼ = aⱼ x^(a - eⱼ)`. -/
def dmono (x : List ℚ) (a : List ℕ) (j : ℕ) : ℚ := ((a.getD j 0 : ℕ) : ℚ) * mono x (lower a j)

/-- `∂/∂xⱼ` of the reaction part of species `i`. -/
def drate (x : List ℚ) (i j : ℕ) : List ((List ℕ × List ℕ) × ℚ) → ℚ
  | [] => 0
  | ((a, b), k) :: rs => k * dmono x a j * (((b.getD i 0 : ℕ) : ℚ) - ((a.getD i 0 : ℕ) : ℚ)) + drate x i j rs

/-- The Jacobian matrix of `rhs` at `x`, as a list of rows. -/
def jac (n : ℕ) (rx : List (List ℕ × List ℕ)) (k d x : List ℚ) : List (List ℚ) :=
  (List.range n).map fun i => (List.range n).map fun j =>
    (if i = j then -(d.getD i 0) else 0) + drate x i j (rx.zip k)

/-- Delete the first row and column `j`. -/
def minorL (M : List (List ℚ)) (j : ℕ) : List (List ℚ) := (M.drop 1).map fun row => row.eraseIdx j

/-- Determinant of an `n × n` matrix by cofactor expansion along the first row. -/
def detL : ℕ → List (List ℚ) → ℚ
  | 0, _ => 1
  | n + 1, M => ((List.range (n + 1)).map fun j =>
      (-1 : ℚ) ^ j * (M.headD []).getD j 0 * detL n (minorL M j)).sum

/-- Two different positive steady states for some positive rate constants, both nondegenerate. -/
def NondegMultistationary (n : ℕ) (rx : List (List ℕ × List ℕ)) : Prop :=
  ∃ k u d x y : List ℚ, Pos rx.length k ∧ Pos n u ∧ Pos n d ∧ Pos n x ∧ Pos n y ∧ x ≠ y ∧
    rhs n rx k u d x = List.replicate n 0 ∧ rhs n rx k u d y = List.replicate n 0 ∧
    detL n (jac n rx k d x) ≠ 0 ∧ detL n (jac n rx k d y) ≠ 0

theorem NondegMultistationary.toMultistationary {n : ℕ} {rx : List (List ℕ × List ℕ)}
    (h : NondegMultistationary n rx) : Multistationary n rx := by
  obtain ⟨k, u, d, x, y, h1, h2, h3, h4, h5, h6, h7, h8, -, -⟩ := h
  exact ⟨k, u, d, x, y, h1, h2, h3, h4, h5, h6, h7, h8⟩

end CSTR
