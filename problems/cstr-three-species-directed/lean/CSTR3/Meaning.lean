import CSTR3.Bist
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The Jacobian matrix is the matrix of partial derivatives, in the sense of Mathlib -/

namespace CSTR3

lemma mono_hasDerivAt (z : Fin 3 → ℝ) (c : Cx) (j : Fin 3) :
    HasDerivAt (fun t => mono (Function.update z j t) c) (dmono z c j) (z j) := by
  have e : ∀ w : Fin 3 → ℝ, mono w c = w 0 ^ c.1 * w 1 ^ c.2.1 * w 2 ^ c.2.2 := fun w => by
    simp [mono, Fin.prod_univ_three, co]
  simp only [e]
  fin_cases j
  · simpa [dmono, Function.update] using ((hasDerivAt_pow c.1 (z 0)).mul_const (z 1 ^ c.2.1)).mul_const (z 2 ^ c.2.2)
  · simpa [dmono, Function.update] using ((hasDerivAt_pow c.2.1 (z 1)).const_mul (z 0 ^ c.1)).mul_const (z 2 ^ c.2.2)
  · simpa [dmono, Function.update] using (hasDerivAt_pow c.2.2 (z 2)).const_mul (z 0 ^ c.1 * z 1 ^ c.2.1)

theorem jac_hasDerivAt (N : Finset Rx) (k : Rx → ℝ) (u d z : Fin 3 → ℝ) (i j : Fin 3) :
    HasDerivAt (fun t => field N k u d (Function.update z j t) i) (jac N k d z i j) (z j) := by
  unfold field jac
  refine HasDerivAt.add ?_ ?_
  · by_cases h : i = j
    · subst h
      simpa using ((hasDerivAt_id (z i)).const_mul (d i)).const_sub (u i)
    · simp only [Function.update_of_ne h, if_neg h]
      exact hasDerivAt_const _ _
  · refine HasDerivAt.fun_sum fun r _ => ?_
    simpa only [mul_assoc] using ((mono_hasDerivAt z r.1 j).const_mul (k r)).mul_const (dl r i)

end CSTR3
