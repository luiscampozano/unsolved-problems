import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# The fully open mass-action field (light-weight copy)

The same definitions as `CSTR.Inj.mono` and `CSTR.Inj.field` (`Injective.lean`, see
`CSTR.Bridge.field_eq`), with light imports, for the certificate files.
-/

namespace CSTR.F

variable {n r : ℕ}

/-- `x ^ a = ∏ᵢ xᵢ ^ aᵢ`. -/
noncomputable def mono (x : Fin n → ℝ) (a : Fin n → ℕ) : ℝ := ∏ i, x i ^ a i

/-- `fᵢ(x) = uᵢ - dᵢ xᵢ + Σ_ρ k_ρ x^{a ρ} (b ρ i - a ρ i)`. -/
noncomputable def field (a b : Fin r → Fin n → ℕ) (k : Fin r → ℝ) (u d x : Fin n → ℝ) (i : Fin n) : ℝ :=
  u i - d i * x i + ∑ ρ, k ρ * mono x (a ρ) * ((b ρ i : ℝ) - a ρ i)

end CSTR.F
