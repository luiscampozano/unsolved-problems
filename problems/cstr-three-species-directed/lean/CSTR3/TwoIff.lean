import CSTR3.NoBistAtoms
import CSTR3.NoBad

/-!
# Bistability does not depend on the names of the species

With `Bistable.perm`, the classification with at most two reactions becomes an equivalence, `bistable_two_iff`.
-/

namespace CSTR3

open Finset KB

lemma jac_perm_eq (N : Finset Rx) (K : Rx → ℝ) (d z : Fin 3 → ℝ) (s : Equiv.Perm (Fin 3)) :
    jac (N.image (pmr s)) (fun r => K (pmr s⁻¹ r)) (d ∘ s) (z ∘ s) = (jac N K d z).submatrix s s := by
  have back : ∀ r, pmr s⁻¹ (pmr s r) = r := fun r => by rw [pmr_pmr, mul_inv_cancel, pmr_one]
  ext i j
  rw [Matrix.submatrix_apply, jac, jac, sum_image fun a _ b _ h => pmr_inj s h]
  congr 1
  · by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg fun h' => h (s.injective h')]
  · exact sum_congr rfl fun r _ => by rw [back, dl_pmr, show (pmr s r).1 = pm s r.1 from rfl, dmono_pm]

lemma Stable.submatrix {J : Matrix (Fin 3) (Fin 3) ℝ} (h : Stable J) (s : Equiv.Perm (Fin 3)) : Stable (J.submatrix s s) := by
  intro w hw
  refine h w ?_
  rw [← Matrix.det_submatrix_equiv_self s, ← hw]
  congr 1
  ext i j
  simp [Matrix.one_apply, s.injective.eq_iff]

/-- **Renaming the species preserves bistability.** -/
theorem Bistable.perm {N : Finset Rx} (h : Bistable N) (s : Equiv.Perm (Fin 3)) : Bistable (N.image (pmr s)) := by
  obtain ⟨K, u, d, x, y, hK, hu, hd, hx, hy, hxy, hfx, hfy, sx, sy⟩ := h
  have back : ∀ r, pmr s⁻¹ (pmr s r) = r := fun r => by rw [pmr_pmr, mul_inv_cancel, pmr_one]
  refine ⟨fun r => K (pmr s⁻¹ r), u ∘ s, d ∘ s, x ∘ s, y ∘ s, fun r hr => ?_, fun i => hu _, fun i => hd _, fun i => hx _, fun i => hy _,
    fun e => hxy ?_, fun i => (field_pm N K u d x s i).trans (hfx _), fun i => (field_pm N K u d y s i).trans (hfy _), ?_, ?_⟩
  · obtain ⟨r0, h0, rfl⟩ := mem_image.1 hr
    simpa only [back] using hK r0 h0
  · exact s.surjective.injective_comp_right e
  · rw [jac_perm_eq]; exact sx.submatrix s
  · rw [jac_perm_eq]; exact sy.submatrix s

/-- **Bistability with at most two reactions.**  Such a network is bistable if and only if it is, up to a permutation of the species,
one of the atoms 13 to 22 (numbers 12 to 21 here). -/
theorem bistable_two_iff {N : Finset Rx} (hN : ∀ r ∈ N, IsRx r) (hc : N.card ≤ 2) :
    Bistable N ↔ ∃ q ∈ List.range' 12 10, ∃ s, (atomN q).image (pmr s) = N := by
  refine ⟨bistable_two_reactions hN hc, ?_⟩
  rintro ⟨q, hq, s, rfl⟩
  exact (bistable_atoms q (two_bist q hq)).perm s

end CSTR3
