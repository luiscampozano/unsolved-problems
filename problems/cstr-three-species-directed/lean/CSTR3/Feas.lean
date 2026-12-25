import CSTR3.Base
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Inheritance: adding reactions keeps two steady states, also when they agree in one species

`Feas N`: at some ratios `l ≠ (1,1,1)` the inflow and outflow of every species with `l i ≠ 1` come out positive; nothing is
asked of a species with `l i = 1`, and there is at most one of those.  This is an open condition on the rate constants, so
it survives adding reactions with a small constant (`Feas.mono`).

`ms_of_feas`: it suffices for two steady states.  If species `e` has `l e = 1`, its two concentrations need not agree
once reactions are added.  Give species `e` a large outflow rate `M` and look for `l e = 1 + t` with `M t = A_e(t)`: by the
intermediate value theorem there is a solution with `t` as small as we like, and the other species do not notice.
-/

namespace CSTR3

def Feas (N : Finset Rx) : Prop :=
  ∃ (K : Rx → ℝ) (l : Fin 3 → ℝ) (e : Fin 3), (∀ r ∈ N, 0 < K r) ∧ (∀ i, 0 < l i) ∧ (∀ i, i ≠ e → l i ≠ 1) ∧
    (∀ i, l i ≠ 1 → 0 < (l i - 1) * sA N K l i ∧ 0 < (l i - 1) * sB N K l i)

lemma eps_small {ι : Type} (s : Finset ι) (f g : ι → ℝ) (h : ∀ i ∈ s, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, 0 < f i + ε * g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, he, H⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have fa := h a (Finset.mem_insert_self a s)
    have hD : 0 < |g a| + 1 := by positivity
    refine ⟨min ε (f a / (|g a| + 1)), lt_min he (by positivity), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · have h1 : min ε (f i / (|g i| + 1)) * (|g i| + 1) ≤ f i := (le_div_iff₀ hD).1 (min_le_right _ _)
      have h0 : 0 < min ε (f i / (|g i| + 1)) := lt_min he (by positivity)
      have h2 := mul_le_mul_of_nonneg_left (neg_abs_le (g i)) h0.le
      nlinarith
    · have h0 : 0 < min ε (f a / (|g a| + 1)) := lt_min he (by positivity)
      have h1 := H i hi
      have h2 := h i (Finset.mem_insert_of_mem hi)
      rcases le_or_gt 0 (g i) with hg | hg
      · have := mul_nonneg h0.le hg; linarith
      · have := mul_le_mul_of_nonpos_right (min_le_left ε (f a / (|g a| + 1))) hg.le; linarith

/-- **Inheritance**, for the open condition. -/
theorem Feas.mono {N N' : Finset Rx} (hs : N ⊆ N') (h : Feas N) : Feas N' := by
  classical
  obtain ⟨K, l, e, hK, hl, hne, H⟩ := h
  -- index: species and one of the two inequalities
  set f : Fin 3 × Bool → ℝ := fun x => (l x.1 - 1) * (if x.2 then sA N K l x.1 else sB N K l x.1) with hf
  set g : Fin 3 × Bool → ℝ := fun x => (l x.1 - 1) *
    (if x.2 then sA (N' \ N) (fun _ => 1) l x.1 else sB (N' \ N) (fun _ => 1) l x.1) with hg
  obtain ⟨ε, he, E⟩ := eps_small (Finset.univ.filter fun x : Fin 3 × Bool => l x.1 ≠ 1) f g (by
    rintro ⟨i, b⟩ hi
    have := H i (Finset.mem_filter.1 hi).2
    cases b <;> simp only [hf] <;> [exact this.2; exact this.1])
  set K' : Rx → ℝ := fun r => if r ∈ N then K r else ε with hK'
  have split : ∀ t : Rx → ℝ, ∑ r ∈ N', K' r * t r = ∑ r ∈ N, K r * t r + ε * ∑ r ∈ N' \ N, 1 * t r := by
    intro t
    rw [← Finset.sum_sdiff hs, add_comm, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun r hr => by simp [hK', hr]
    · exact Finset.sum_congr rfl fun r hr => by simp [hK', (Finset.mem_sdiff.1 hr).2]
  refine ⟨K', l, e, fun r _ => ?_, hl, hne, fun i hi => ⟨?_, ?_⟩⟩
  · simp only [hK']; split
    · exact hK r ‹_›
    · exact he
  · have := E (i, true) (by simp [hi])
    simp only [hf, hg, if_true, sA, mul_assoc] at this ⊢
    rw [split]; linarith
  · have := E (i, false) (by simp [hi])
    simp only [hf, hg, sB, mul_assoc] at this ⊢
    rw [split]
    simp only [Bool.false_eq_true, if_false] at this
    linarith

lemma cont_sA (N : Finset Rx) (K : Rx → ℝ) (i : Fin 3) : Continuous fun l => sA N K l i := by
  unfold sA mono; fun_prop
lemma cont_sB (N : Finset Rx) (K : Rx → ℝ) (i : Fin 3) : Continuous fun l => sB N K l i := by
  unfold sB mono; fun_prop

theorem ms_of_feas {N : Finset Rx} (h : Feas N) : MS N := by
  classical
  obtain ⟨K, l, e, hK, hl, hne, H⟩ := h
  -- all species with `l i ≠ 1`: solve for inflow and outflow
  by_cases he : l e = 1
  swap
  · have h1 : ∀ i, l i ≠ 1 := fun i => by
      by_cases h : i = e
      · rw [h]; exact he
      · exact hne i h
    have hs : ∀ i, 0 < (l i - 1) ^ 2 := fun i => by have := sub_ne_zero.2 (h1 i); positivity
    refine ms_of_two hl (fun h => he (congrFun h e)) ⟨K, fun i => sB N K l i / (l i - 1), fun i => sA N K l i / (l i - 1), hK,
      fun i => ?_, fun i => ?_, fun i => (div_mul_cancel₀ _ (sub_ne_zero.2 (h1 i))).symm,
      fun i => (div_mul_cancel₀ _ (sub_ne_zero.2 (h1 i))).symm⟩
    · have : sB N K l i / (l i - 1) = (l i - 1) * sB N K l i / (l i - 1) ^ 2 := by
        have := sub_ne_zero.2 (h1 i); field_simp
      dsimp only; rw [this]; exact div_pos (H i (h1 i)).2 (hs i)
    · have : sA N K l i / (l i - 1) = (l i - 1) * sA N K l i / (l i - 1) ^ 2 := by
        have := sub_ne_zero.2 (h1 i); field_simp
      dsimp only; rw [this]; exact div_pos (H i (h1 i)).1 (hs i)
  -- one species `e` with `l e = 1`: move it by `t`
  set L : ℝ → Fin 3 → ℝ := fun t => Function.update l e (1 + t) with hL
  have L0 : L 0 = l := by simp only [hL, add_zero, ← he, Function.update_eq_self]
  have Le : ∀ t, L t e = 1 + t := fun t => by simp [hL]
  have Li : ∀ t i, i ≠ e → L t i = l i := fun t i hi => by simp [hL, hi]
  have cL : Continuous L := by
    simp only [hL]; exact continuous_const.update e (continuous_const.add continuous_id)
  have cA : ∀ i, Continuous fun t => sA N K (L t) i := fun i => (cont_sA N K i).comp cL
  have cB : ∀ i, Continuous fun t => sB N K (L t) i := fun i => (cont_sB N K i).comp cL
  -- the other inequalities survive for small `t`
  have near : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ t, |t| ≤ η → ∀ i, i ≠ e →
      0 < (l i - 1) * sA N K (L t) i ∧ 0 < (l i - 1) * sB N K (L t) i := by
    have ev : ∀ᶠ t in nhds (0 : ℝ), ∀ i, i ≠ e → 0 < (l i - 1) * sA N K (L t) i ∧ 0 < (l i - 1) * sB N K (L t) i := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : i = e
      · exact Filter.Eventually.of_forall fun t h => absurd hi h
      · have h := H i (hne i hi)
        have a1 : ∀ᶠ t in nhds (0 : ℝ), 0 < (l i - 1) * sA N K (L t) i :=
          ((continuous_const.mul (cA i)).tendsto' 0 ((l i - 1) * sA N K l i) (by show (l i - 1) * sA N K (L 0) i = _; rw [L0])).eventually (lt_mem_nhds h.1)
        have b1 : ∀ᶠ t in nhds (0 : ℝ), 0 < (l i - 1) * sB N K (L t) i :=
          ((continuous_const.mul (cB i)).tendsto' 0 ((l i - 1) * sB N K l i) (by show (l i - 1) * sB N K (L 0) i = _; rw [L0])).eventually (lt_mem_nhds h.2)
        exact (a1.and b1).mono fun t ht _ => ht
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 ev
    refine ⟨min (δ / 2) (1 / 2), by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun t ht => hb ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (ht.trans (min_le_left _ _)) (by linarith)
  obtain ⟨η, η0, η1, hη⟩ := near
  -- bound for `A_e` on `[-η, η]`
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ t ∈ Set.Icc (-η) η, |sA N K (L t) e| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -η) (b := η)).bddAbove_image (continuous_abs.comp (cA e)).continuousOn
    exact ⟨C, fun t ht => hC (Set.mem_image_of_mem _ ht)⟩
  set F : ℝ := ∑ r ∈ N, K r * dl r e with hF
  set M : ℝ := (|C| + 1) / η + |F| + 1 with hM
  have M0 : 0 < M := by positivity
  have MC : C < M * η := by
    have : M * η = |C| + 1 + (|F| + 1) * η := by rw [hM]; field_simp; ring
    have h2 : 0 ≤ (|F| + 1) * η := by positivity
    linarith [le_abs_self C]
  have MF : F < M := by
    have : 0 ≤ (|C| + 1) / η := by positivity
    linarith [le_abs_self F]
  obtain ⟨t, ht, hroot⟩ : ∃ t ∈ Set.Icc (-η) η, M * t - sA N K (L t) e = 0 := by
    have c : ContinuousOn (fun t => M * t - sA N K (L t) e) (Set.Icc (-η) η) :=
      ((continuous_const.mul continuous_id).sub (cA e)).continuousOn
    have h1 := abs_le.1 (hC (-η) ⟨le_rfl, by linarith⟩)
    have h2 := abs_le.1 (hC η ⟨by linarith, le_rfl⟩)
    have := intermediate_value_Icc (by linarith : -η ≤ η) c
    exact this ⟨by linarith [h1.1], by linarith [h2.2]⟩
  have Lpos : ∀ i, 0 < L t i := fun i => by
    by_cases hi : i = e
    · rw [hi, Le]; linarith [ht.1]
    · rw [Li t i hi]; exact hl i
  have hother := hη t (abs_le.2 ht)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ e := by
    fin_cases e
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  refine ms_of_two Lpos (fun h => hne j hj (by rw [← Li t j hj, h])) ⟨K, fun i => if i = e then M - F else sB N K (L t) i / (l i - 1),
    fun i => if i = e then M else sA N K (L t) i / (l i - 1), hK, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · dsimp only; split
    · linarith
    · rename_i hi
      have := (hother i hi).2
      have h1 := sub_ne_zero.2 (hne i hi)
      have : sB N K (L t) i / (l i - 1) = (l i - 1) * sB N K (L t) i / (l i - 1) ^ 2 := by field_simp
      rw [this]; positivity
  · dsimp only; split
    · exact M0
    · rename_i hi
      have := (hother i hi).1
      have h1 := sub_ne_zero.2 (hne i hi)
      have : sA N K (L t) i / (l i - 1) = (l i - 1) * sA N K (L t) i / (l i - 1) ^ 2 := by field_simp
      rw [this]; positivity
  · dsimp only; split
    · rename_i hi; subst hi; rw [Le]; linear_combination -hroot
    · rename_i hi; rw [Li t i hi]; exact (div_mul_cancel₀ _ (sub_ne_zero.2 (hne i hi))).symm
  · dsimp only; split
    · rename_i hi; subst hi
      have e1 : sB N K (L t) i = sA N K (L t) i - F * (L t i - 1) := by
        rw [sA, sB, hF, Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
      rw [e1, Le]; linear_combination -hroot
    · rename_i hi; rw [Li t i hi]; exact (div_mul_cancel₀ _ (sub_ne_zero.2 (hne i hi))).symm

end CSTR3
