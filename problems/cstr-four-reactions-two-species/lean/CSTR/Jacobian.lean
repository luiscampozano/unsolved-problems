import CSTR.DirAll
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# `jacR` is the Jacobian matrix

`jacR` is written with an explicit formula.  Here each entry is proved to be the partial derivative, in the sense of
Mathlib (`HasDerivAt`), of the field `fieldR`.  With this, "nondegenerate" in `StrongMS` has its usual meaning.
-/

namespace CSTR.Coverage

open CSTR.TwoTanks

/-- `dm` is the partial derivative of the monomial. -/
lemma mono_hasDerivAt (x : Fin 2 → ℝ) (a : Cx) (j : Fin 2) :
    HasDerivAt (fun t => F.mono (Function.update x j t) a) (dm x a j) (x j) := by
  simp only [mono_two, dm]
  fin_cases j
  · have h := (hasDerivAt_pow (a 0) (x 0)).mul_const (x 1 ^ a 1)
    simpa [mul_assoc] using h
  · have h := (hasDerivAt_pow (a 1) (x 1)).const_mul (x 0 ^ a 0)
    simpa [mul_left_comm] using h

lemma sum_hasDerivAt {ι : Type} (g : ι → ℝ → ℝ) (g' : ι → ℝ) (t : ℝ) : ∀ l : List ι, (∀ e ∈ l, HasDerivAt (g e) (g' e) t) →
    HasDerivAt (fun s => (l.map fun e => g e s).sum) (l.map g').sum t
  | [], _ => by simpa using hasDerivAt_const t (0 : ℝ)
  | e :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact (h e List.mem_cons_self).add (sum_hasDerivAt g g' t l fun f hf => h f (List.mem_cons_of_mem _ hf))

/-- **Entry `(i, j)` of `jacR` is `∂fᵢ/∂xⱼ`**, for every network, all constants and all states. -/
theorem jacR_hasDerivAt (rx : List (List ℕ × List ℕ)) (k : List ℕ × List ℕ → ℝ) (u d x : Fin 2 → ℝ) (i j : Fin 2) :
    HasDerivAt (fun t => fieldR rx k u d (Function.update x j t) i) (jacR rx k d x i j) (x j) := by
  have h1 : HasDerivAt (fun t => u i - d i * Function.update x j t i) (if i = j then -d i else 0) (x j) := by
    by_cases h : i = j
    · subst h
      simpa using ((hasDerivAt_id (x i)).const_mul (d i)).const_sub (u i)
    · simpa [Function.update_of_ne h, h] using hasDerivAt_const (x j) (u i - d i * x i)
  refine h1.add (sum_hasDerivAt (fun e t => k e * F.mono (Function.update x j t) (cx e.1) * ((cx e.2 i : ℝ) - cx e.1 i))
    (fun e => k e * (dm x (cx e.1) j * ((cx e.2 i : ℝ) - cx e.1 i))) (x j) rx fun e _ => ?_)
  simpa [mul_assoc] using ((mono_hasDerivAt x (cx e.1) j).const_mul (k e)).mul_const ((cx e.2 i : ℝ) - cx e.1 i)

/-! ### The reversible networks, with nondegenerate states -/

lemma netOf_dirs (s : ℕ) (hs : s < 8192) : ∀ e ∈ netOf s, e ∈ dirs := by
  have h : ∀ e ∈ netOf 8191, e ∈ dirs := by decide +kernel
  exact fun e he => h e (netOf_mono (sub_full s hs) he)

/-- A reversible network has two nondegenerate steady states, for some constants, if and only if it contains one of the
13 minimal networks. -/
theorem classification_nondeg (s : ℕ) (hs : s < 8192) : StrongMS (netOf s) ↔ hasMin s = true :=
  (multistationary_iff_strong _ (nodup_netOf s) (netOf_dirs s hs)).symm.trans (classification s hs)

/-- The two classifications agree on reversible networks. -/
theorem hasMin_iff_hasAtom (s : ℕ) (hs : s < 8192) : hasMin s = true ↔ HasAtom (netOf s) :=
  (classification s hs).symm.trans (classification_dir _ (nodup_netOf s) (netOf_dirs s hs))

end CSTR.Coverage
