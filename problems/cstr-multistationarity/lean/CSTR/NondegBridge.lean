import CSTR.Nondeg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Bridge: `detL` of `jac` is the determinant of the Jacobian

`CSTR.detL` (cofactor expansion of a list of rows) equals `Matrix.det` of the corresponding matrix.
-/

namespace CSTR

open Matrix

/-- The `n × n` matrix read from a list of rows (missing entries are `0`). -/
def toMat (n : ℕ) (M : List (List ℚ)) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => (M.getD i []).getD j 0

theorem listsum_range (f : ℕ → ℚ) : ∀ m : ℕ, ((List.range m).map f).sum = ∑ i : Fin m, f i
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, listsum_range f m, Fin.sum_univ_castSucc]
    simp

theorem minorL_entry (M : List (List ℚ)) (j : ℕ) (r c : ℕ) :
    ((minorL M j).getD r []).getD c 0 = (M.getD (r + 1) []).getD (if c < j then c else c + 1) 0 := by
  simp only [minorL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop]
  rw [show 1 + r = r + 1 by omega]
  rcases M[r + 1]? with _ | row
  · simp
  · simp only [Option.map_some, Option.getD_some, List.getElem?_eraseIdx]
    split_ifs <;> rfl

theorem detL_eq_det : ∀ (n : ℕ) (M : List (List ℚ)), detL n M = Matrix.det (toMat n M)
  | 0, M => by simp [detL, toMat]
  | n + 1, M => by
    rw [Matrix.det_succ_row_zero, detL, listsum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [detL_eq_det n (minorL M j)]
    have hsub : toMat n (minorL M j) = Matrix.submatrix (toMat (n + 1) M) Fin.succ j.succAbove := by
      ext r c
      simp only [toMat, Matrix.of_apply, Matrix.submatrix_apply, minorL_entry]
      congr 2
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp
    rw [hsub]
    simp only [toMat, List.headD_eq_head?_getD, List.getD_eq_getElem?_getD, Matrix.of_apply, Fin.val_zero]
    congr 2
    cases M <;> rfl

end CSTR
