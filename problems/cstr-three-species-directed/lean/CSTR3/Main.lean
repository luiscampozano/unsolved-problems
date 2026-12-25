import CSTR3.Geo
import CSTR3.Wit0
import CSTR3.Wit1
import CSTR3.Wit2
import CSTR3.Wit3

/-!
# Classification: fully open bimolecular networks on three species, any number of directed reactions
-/

namespace CSTR3

theorem wit_all {q : ℕ} (h : q < nAtoms) : ∃ n, witChk q n = true := by
  unfold nAtoms at h
  rcases lt_or_ge q 324 with h1 | h1
  · obtain ⟨n, hn⟩ := witAll_spec _ _ wit0_ok q (by rw [wit0_len]; omega)
    exact ⟨n, by simpa using hn⟩
  rcases lt_or_ge q 648 with h2 | h2
  · obtain ⟨n, hn⟩ := witAll_spec _ _ wit1_ok (q - 324) (by rw [wit1_len]; omega)
    exact ⟨n, by rwa [show 324 + (q - 324) = q by omega] at hn⟩
  rcases lt_or_ge q 972 with h3 | h3
  · obtain ⟨n, hn⟩ := witAll_spec _ _ wit2_ok (q - 648) (by rw [wit2_len]; omega)
    exact ⟨n, by rwa [show 648 + (q - 648) = q by omega] at hn⟩
  · obtain ⟨n, hn⟩ := witAll_spec _ _ wit3_ok (q - 972) (by rw [wit3_len]; omega)
    exact ⟨n, by rwa [show 972 + (q - 972) = q by omega] at hn⟩

/-- **Existence.**  A network that contains an atom has two steady states. -/
theorem ms_of_hasAtom {N : Finset Rx} (h : HasAtom N) : MS N := by
  obtain ⟨q, hq, s, hs⟩ := h
  obtain ⟨n, hn⟩ := wit_all hq
  exact ms_of_feas (feas_of_witChk hn s hs)

lemma hasAtom_of_image {N : Finset Rx} {s : Equiv.Perm (Fin 3)} (h : HasAtom (N.image (pmr s))) : HasAtom N := by
  obtain ⟨q, hq, t, ht⟩ := h
  refine ⟨q, hq, t * s⁻¹, fun r hr => ?_⟩
  obtain ⟨r0, h0, e⟩ := Finset.mem_image.1 (ht r hr)
  have : r0 = pmr (t * s⁻¹) r := by
    rw [← pmr_pmr, ← e, pmr_pmr, mul_inv_cancel, pmr_one]
  rwa [← this]

lemma isRx_image {N : Finset Rx} (hN : ∀ r ∈ N, IsRx r) (s : Equiv.Perm (Fin 3)) : ∀ r ∈ N.image (pmr s), IsRx r := by
  intro r hr
  obtain ⟨r0, h0, rfl⟩ := Finset.mem_image.1 hr
  have sz : ∀ c, size (pm s c) = size c := fun c => by
    have : ∀ c : Cx, size c = ∑ i, co c i := fun c => by simp [size, co, Fin.sum_univ_three]
    rw [this, this, ← Equiv.sum_comp s (co c)]
    exact Finset.sum_congr rfl fun i _ => co_pm s c i
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN r0 h0
  refine ⟨by rw [pmr, sz]; exact h1, by rw [pmr, sz]; exact h2, fun h => h3 ?_, by simp only [pmr, sz]; exact h4,
    by simp only [pmr, sz]; exact h5⟩
  have := congrArg (pm s⁻¹) h
  simpa only [pmr, pm_pm, mul_inv_cancel, pm_one] using this

lemma sorted_case {N : Finset Rx} (hN : ∀ r ∈ N, IsRx r) (hno : ¬ HasAtom N) {l : Fin 3 → ℝ} (hl : ∀ i, 0 < l i)
    (hne : l ≠ fun _ => 1) (a : l 1 ≤ l 0) (b : l 2 ≤ l 1) (c : 1 ≤ l 1) : ¬ Two N l := by
  have h : G (Real.log (l 0)) (Real.log (l 1)) (Real.log (l 2)) := by
    refine geo (fun h => hne ?_) (Real.log_le_log (hl _) a) (Real.log_le_log (hl _) b) (Real.log_nonneg c)
    have e : ∀ i, Real.log (l i) = 0 → l i = 1 := fun i hi => by rw [← Real.exp_log (hl i), hi, Real.exp_zero]
    funext i; fin_cases i <;> [exact e 0 h.1; exact e 1 h.2.1; exact e 2 h.2.2]
  obtain ⟨R, hR, x, y, z, hx, hy, hz, h0, h1, h2⟩ := h
  refine rays_good R hR N l hN hno hl ⟨![x, y, z], fun j => ?_, fun i => ?_⟩
  · fin_cases j <;> [exact hx; exact hy; exact hz]
  · fin_cases i <;> [exact h0; exact h1; exact h2]

lemma exists_sort (l : Fin 3 → ℝ) : ∃ s : Equiv.Perm (Fin 3), l (s 1) ≤ l (s 0) ∧ l (s 2) ≤ l (s 1) := by
  have P : ∀ s ∈ perms, l (s 1) ≤ l (s 0) → l (s 2) ≤ l (s 1) → ∃ s : Equiv.Perm (Fin 3), l (s 1) ≤ l (s 0) ∧ l (s 2) ≤ l (s 1) :=
    fun s _ h1 h2 => ⟨s, h1, h2⟩
  simp only [perms, List.forall_mem_cons] at P
  obtain ⟨p1, p2, p3, p4, p5, p6, -⟩ := P
  rcases le_total (l 0) (l 1) with a | a <;> rcases le_total (l 1) (l 2) with b | b <;> rcases le_total (l 0) (l 2) with c | c
  · exact p6 b a
  · exact p6 b a
  · exact p4 b c
  · exact p3 a c
  · exact p5 c a
  · exact p2 c b
  · exact p1 a b
  · exact p1 a b

/-- **Uniqueness.**  A network without an atom has at most one steady state, whatever its number of reactions. -/
theorem not_ms_of_not_hasAtom {N : Finset Rx} (hN : ∀ r ∈ N, IsRx r) (hno : ¬ HasAtom N) : ¬ MS N := by
  rintro ⟨k, u, d, x, y, hk, hu, hd, hx, hy, hxy, hfx, hfy⟩
  have go : ∀ {x y : Fin 3 → ℝ}, (∀ i, 0 < x i) → (∀ i, 0 < y i) → x ≠ y → (∀ i, field N k u d x i = 0) →
      (∀ i, field N k u d y i = 0) → ∀ s : Equiv.Perm (Fin 3), y (s 1) / x (s 1) ≤ y (s 0) / x (s 0) →
      y (s 2) / x (s 2) ≤ y (s 1) / x (s 1) → 1 ≤ y (s 1) / x (s 1) → False := by
    intro x y hx hy hxy hfx hfy s h1 h2 h3
    have T := (two_of_states hk hu hd hx hfx hfy).perm s
    refine sorted_case (isRx_image hN s) (fun h => hno (hasAtom_of_image h)) (fun i => div_pos (hy _) (hx _)) (fun h => hxy ?_)
      h1 h2 h3 T
    funext i
    have := congrFun h (s⁻¹ i)
    change y (s (s⁻¹ i)) / x (s (s⁻¹ i)) = 1 at this
    rw [show s (s⁻¹ i) = i from s.apply_symm_apply i] at this
    exact ((div_eq_one_iff_eq (hx i).ne').1 this).symm
  obtain ⟨s, h1, h2⟩ := exists_sort fun i => y i / x i
  rcases le_total 1 (y (s 1) / x (s 1)) with h | h
  · exact go hx hy hxy hfx hfy s h1 h2 h
  · have inv : ∀ i j, y i / x i ≤ y j / x j → x j / y j ≤ x i / y i := fun i j h => by
      rw [div_le_div_iff₀ (hx _) (hx _)] at h; rw [div_le_div_iff₀ (hy _) (hy _)] <;> linarith
    have sw : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    refine go hy hx hxy.symm hfy hfx (s * Equiv.swap 0 2) ?_ ?_ ?_
    · simpa [sw] using inv _ _ h2
    · simpa [sw] using inv _ _ h1
    · have : 1 ≤ x (s 1) / y (s 1) := by rw [one_le_div (hy _)]; rwa [div_le_one (hx _)] at h
      simpa [sw] using this

/-- **Classification.**  A fully open bimolecular network on three species, with any number of directed reactions, has two
different positive steady states for some rate constants **if and only if** it contains one of the atoms, up to a
permutation of the species. -/
theorem classification {N : Finset Rx} (hN : ∀ r ∈ N, IsRx r) : MS N ↔ HasAtom N :=
  ⟨fun h => by by_contra hc; exact not_ms_of_not_hasAtom hN hc h, ms_of_hasAtom⟩

/-- **Inheritance.**  Adding reactions keeps two steady states, also when the two states agree in some species. -/
theorem MS.mono {N N' : Finset Rx} (hN : ∀ r ∈ N, IsRx r) (hs : N ⊆ N') (h : MS N) : MS N' := by
  obtain ⟨q, hq, s, H⟩ := (classification hN).1 h
  exact ms_of_hasAtom ⟨q, hq, s, fun r hr => hs (H r hr)⟩

end CSTR3
