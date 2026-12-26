import CSTR3.NoBad
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Two states that agree in some species can be moved apart

In units where one state is `(1,1,1)`, let the other one be `l`.  Where `l_i = 1` the outflow `d_i` cannot be recovered from `l` and the rate
constants.  We move both along lines, `l + t v` and `K + t κ`, and recover `d_i(t) = A_i(t) / (l_i(t) - 1)`.  Since `A_i(0) = 0`, its limit at
`t = 0` is `A_i'(0) / v_i`, and `κ`, `v` are chosen so that this limit is `d_i` (`push`).  No implicit function theorem is needed.

Conclusion (`uncoincide`): if a network has two steady states with negative determinants, then it has two of them that differ in the three
species, or that agree exactly in one species `e` such that every reaction that changes `e` has a reactant made of `e` alone (`Aut`).
-/

namespace CSTR3.KB

open Finset Filter Topology

def SS (N : Finset Rx) (K : Rx → ℝ) (i : Fin 3) : ℝ := ∑ r ∈ N, K r * dl r i

/-- `BadS` with its constants; the inflow is `d - SS`. -/
def Pt (N : Finset Rx) (K : Rx → ℝ) (d l : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 < l i) ∧ (∀ r ∈ N, 0 < K r) ∧ (∀ i, 0 < d i) ∧ (∀ i, 0 < d i - SS N K i) ∧ (∀ i, sA N K l i = d i * (l i - 1)) ∧
    (jac N K d fun _ => 1).det < 0 ∧ (jac N K d l).det < 0

lemma field_one (N : Finset Rx) (K : Rx → ℝ) (u d : Fin 3 → ℝ) (i : Fin 3) : field N K u d (fun _ => 1) i = u i - d i + SS N K i := by
  simp only [field, mono_one, mul_one, SS]
lemma field_l (N : Finset Rx) (K : Rx → ℝ) (u d l : Fin 3 → ℝ) (i : Fin 3) : field N K u d l i = u i - d i * l i + (sA N K l i + SS N K i) := by
  rw [field, sA, SS, ← sum_add_distrib]; congr 1; exact sum_congr rfl fun r _ => by ring

lemma Pt.badS {N : Finset Rx} {K : Rx → ℝ} {d l : Fin 3 → ℝ} (h : Pt N K d l) : BadS N l := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨K, fun i => d i - SS N K i, d, h1, h3, h2, fun i => by rw [field_one]; ring, fun i => by rw [field_l, h4]; ring, h5, h6⟩
lemma BadS.pt {N : Finset Rx} {l : Fin 3 → ℝ} (h : BadS N l) (hl : ∀ i, 0 < l i) : ∃ K d, Pt N K d l := by
  obtain ⟨K, u, d, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have e : ∀ i, u i = d i - SS N K i := fun i => by have := h4 i; rw [field_one] at this; linarith
  refine ⟨K, d, hl, h1, h3, fun i => by rw [← e]; exact h2 i, fun i => ?_, h6, h7⟩
  have := h5 i; rw [field_l, e] at this; linarith

lemma mono_path (l v : Fin 3 → ℝ) (c : Cx) : HasDerivAt (fun t : ℝ => mono (fun i => l i + t * v i) c) (∑ j, dmono l c j * v j) 0 := by
  have h : ∀ i, HasDerivAt (fun t : ℝ => l i + t * v i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (l i)
  have H := (((h 0).fun_pow c.1).fun_mul ((h 1).fun_pow c.2.1)).fun_mul ((h 2).fun_pow c.2.2)
  have e : (fun t : ℝ => mono (fun i => l i + t * v i) c) = fun t => (l 0 + t * v 0) ^ c.1 * (l 1 + t * v 1) ^ c.2.1 * (l 2 + t * v 2) ^ c.2.2 := by
    funext t; simp [mono, Fin.prod_univ_three, co]
  rw [e]
  refine H.congr_deriv ?_
  simp only [zero_mul, add_zero, Fin.sum_univ_three, dmono, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Constants and ratios along the lines. -/
abbrev kt (K κ : Rx → ℝ) (t : ℝ) : Rx → ℝ := fun r => K r + t * κ r
abbrev lt' (l v : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ := fun i => l i + t * v i

lemma sA_path (N : Finset Rx) (K κ : Rx → ℝ) (l v : Fin 3 → ℝ) (i : Fin 3) : HasDerivAt (fun t : ℝ => sA N (kt K κ t) (lt' l v t) i)
    (∑ r ∈ N, κ r * dl r i * (mono l r.1 - 1) + ∑ r ∈ N, K r * dl r i * ∑ j, dmono l r.1 j * v j) 0 := by
  simp only [sA]
  rw [← sum_add_distrib]
  refine HasDerivAt.fun_sum fun r _ => ?_
  have h1 : HasDerivAt (fun t : ℝ => (K r + t * κ r) * dl r i) (κ r * dl r i) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (κ r)).const_add (K r)).mul_const (dl r i)
  refine (h1.fun_mul ((mono_path l v r.1).sub_const 1)).congr_deriv ?_
  simp

lemma row_eq (N : Finset Rx) (K : Rx → ℝ) (d l v : Fin 3 → ℝ) (i : Fin 3) :
    ∑ r ∈ N, K r * dl r i * ∑ j, dmono l r.1 j * v j = d i * v i + ∑ j, jac N K d l i j * v j := by
  have h2 : ∀ j, jac N K d l i j * v j = (if i = j then -d i else 0) * v j + ∑ r ∈ N, K r * dl r i * (dmono l r.1 j * v j) := fun j => by
    rw [jac, add_mul, sum_mul]; congr 1; exact sum_congr rfl fun r _ => by ring
  rw [sum_congr rfl fun j _ => h2 j, sum_add_distrib, sum_comm]
  have h3 : ∑ j, (if i = j then -d i else 0) * v j = -d i * v i := by simp [ite_mul]
  rw [h3]; simp only [mul_sum]; ring

/-- **Pushing the second state.** -/
theorem push {N : Finset Rx} {K : Rx → ℝ} {d l : Fin 3 → ℝ} (h : Pt N K d l) (κ : Rx → ℝ) (v : Fin 3 → ℝ)
    (H : ∀ i, l i ≠ 1 ∨ (l i = 1 ∧ v i ≠ 0 ∧ ∑ r ∈ N, κ r * dl r i * (mono l r.1 - 1) + ∑ j, jac N K d l i j * v j = 0) ∨
      (l i = 1 ∧ v i = 0 ∧ ∀ t, sA N (kt K κ t) (lt' l v t) i = 0)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (∃ d', Pt N (kt K κ t) d' (lt' l v t)) ∧ ∀ i, (l i ≠ 1 ∨ v i ≠ 0) → lt' l v t i ≠ 1 := by
  obtain ⟨hl, hK, hd, hu, hA, h1, h2⟩ := h
  have lc : ∀ i, Continuous fun t => lt' l v t i := fun i => by simp only [lt']; fun_prop
  have Lc : Continuous fun t => lt' l v t := continuous_pi lc
  have l0 : lt' l v 0 = l := by funext i; simp [lt']
  have Kc : ∀ r, Continuous fun t => kt K κ t r := fun r => by simp only [kt]; fun_prop
  have k0 : kt K κ 0 = K := by funext r; simp [kt]
  have sAc : ∀ i, Continuous fun t => sA N (kt K κ t) (lt' l v t) i := fun i => by
    simp only [sA]; exact continuous_finset_sum _ fun r _ => ((Kc r).mul continuous_const).mul (((mono_cont r.1).comp Lc).sub continuous_const)
  have le0 : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  classical
  set D : ℝ → Fin 3 → ℝ := fun t i => if l i = 1 ∧ v i = 0 then d i else sA N (kt K κ t) (lt' l v t) i / (lt' l v t i - 1) with hD
  have ne1 : ∀ i, (l i ≠ 1 ∨ v i ≠ 0) → ∀ᶠ t in 𝓝[>] (0 : ℝ), lt' l v t i ≠ 1 := fun i hi => by
    by_cases h3 : l i = 1
    · have hv := hi.resolve_left fun h => h h3
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [lt', h3]
      intro h4
      have : t * v i = 0 := by linarith
      exact (mul_ne_zero (ne_of_gt ht) hv) this
    · exact le0 ((lc i).continuousAt.eventually_ne (by rw [l0]; exact h3))
  have T : ∀ i, Tendsto (fun t => D t i) (𝓝[>] 0) (𝓝 (d i)) := fun i => by
    rcases H i with a | ⟨a, b, c⟩ | ⟨a, b, _⟩
    · have : ContinuousAt (fun t => sA N (kt K κ t) (lt' l v t) i / (lt' l v t i - 1)) 0 :=
        (sAc i).continuousAt.div ((lc i).sub continuous_const).continuousAt (by rw [l0]; exact sub_ne_zero.2 a)
      have T := this.tendsto
      rw [l0, k0, hA, mul_div_cancel_right₀ _ (sub_ne_zero.2 a)] at T
      simp only [hD, a, false_and, if_false]
      exact T.mono_left le0
    · have e := (hasDerivAt_iff_tendsto_slope_zero.1 (sA_path N K κ l v i))
      rw [row_eq, show ∀ x y z : ℝ, x + (y + z) = y + (x + z) by intros; ring, c, add_zero] at e
      have e2 := (e.mono_left (nhdsWithin_mono 0 fun t (ht : 0 < t) => ne_of_gt ht)).div_const (v i)
      rw [mul_div_cancel_right₀ _ b] at e2
      refine e2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have t0 : t ≠ 0 := ne_of_gt ht
      simp only [hD, b, and_false, if_false, zero_add, l0, k0, hA, a, sub_self, mul_zero, sub_zero, smul_eq_mul, lt']
      rw [show 1 + t * v i - 1 = t * v i by ring]
      field_simp
    · simp only [hD, a, b, and_self, if_true]; exact tendsto_const_nhds
  have jt : ∀ z : ℝ → Fin 3 → ℝ, Continuous z → ∀ i j, Tendsto (fun t => jac N (kt K κ t) (D t) (z t) i j) (𝓝[>] 0) (𝓝 (jac N K d (z 0) i j)) := fun z hz i j => by
    simp only [jac]
    refine Tendsto.add ?_ ?_
    · split
      · exact (T i).neg
      · exact tendsto_const_nhds
    · have : Continuous fun t => ∑ r ∈ N, kt K κ t r * (dmono (z t) r.1 j * dl r i) :=
        continuous_finset_sum _ fun r _ => (Kc r).mul (((dmono_cont r.1 j).comp hz).mul continuous_const)
      have := this.tendsto 0
      rw [k0] at this
      exact this.mono_left le0
  have dt : ∀ z : ℝ → Fin 3 → ℝ, Continuous z → Tendsto (fun t => (jac N (kt K κ t) (D t) (z t)).det) (𝓝[>] 0) (𝓝 (jac N K d (z 0)).det) := fun z hz => by
    simp only [Matrix.det_fin_three]
    have J := jt z hz
    exact ((((((((J 0 0).mul (J 1 1)).mul (J 2 2)).sub (((J 0 0).mul (J 1 2)).mul (J 2 1))).sub (((J 0 1).mul (J 1 0)).mul (J 2 2))).add
      (((J 0 1).mul (J 1 2)).mul (J 2 0))).add (((J 0 2).mul (J 1 0)).mul (J 2 1))).sub (((J 0 2).mul (J 1 1)).mul (J 2 0)))
  have E1 : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < lt' l v t i := fun i =>
    le0 ((lc i).continuousAt.eventually (lt_mem_nhds (by show 0 < lt' l v 0 i; rw [l0]; exact hl i)))
  have E2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ r ∈ N, 0 < kt K κ t r := (eventually_all_finset N).2 fun r hr =>
    le0 ((Kc r).continuousAt.eventually (lt_mem_nhds (by show 0 < kt K κ 0 r; rw [k0]; exact hK r hr)))
  have E3 : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < D t i := fun i => (T i).eventually (lt_mem_nhds (hd i))
  have E4 : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < D t i - SS N (kt K κ t) i := fun i => by
    have : Continuous fun t => SS N (kt K κ t) i := by simp only [SS]; exact continuous_finset_sum _ fun r _ => (Kc r).mul continuous_const
    have := this.tendsto 0
    rw [k0] at this
    exact ((T i).sub (this.mono_left le0)).eventually (lt_mem_nhds (hu i))
  have E5 := (dt (fun _ _ => 1) continuous_const).eventually (gt_mem_nhds h1)
  have E6 := (dt (lt' l v) Lc).eventually (gt_mem_nhds (show (jac N K d (lt' l v 0)).det < 0 by rw [l0]; exact h2))
  have E7 : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), (l i ≠ 1 ∨ v i ≠ 0) → lt' l v t i ≠ 1 := fun i => by
    by_cases hi : l i ≠ 1 ∨ v i ≠ 0
    · exact (ne1 i hi).mono fun t ht _ => ht
    · exact Eventually.of_forall fun t h => absurd h hi
  filter_upwards [eventually_all.2 E1, E2, eventually_all.2 E3, eventually_all.2 E4, E5, E6, eventually_all.2 E7] with t a1 a2 a3 a4 a5 a6 a7
  refine ⟨⟨D t, a1, a2, a3, a4, fun i => ?_, a5, a6⟩, a7⟩
  by_cases hi : l i = 1 ∧ v i = 0
  · have : lt' l v t i - 1 = 0 := by simp [lt', hi.1, hi.2]
    rw [this, mul_zero]
    rcases H i with a | ⟨_, b, _⟩ | ⟨_, _, c⟩
    · exact absurd hi.1 a
    · exact absurd hi.2 b
    · exact c t
  · have : lt' l v t i ≠ 1 := a7 i (by by_contra hc; push Not at hc; exact hi hc)
    simp only [hD, if_neg hi]
    exact (div_mul_cancel₀ _ (sub_ne_zero.2 this)).symm

/-- **Free constants.**  A rate constant whose reactant takes the same value in both states, and an outflow of a species where the states agree,
can be changed a little. -/
theorem nudge {N : Finset Rx} {K : Rx → ℝ} {d l : Fin 3 → ℝ} (h : Pt N K d l) (κ : Rx → ℝ) (δ : Fin 3 → ℝ)
    (hκ : ∀ r ∈ N, κ r ≠ 0 → mono l r.1 = 1) (hδ : ∀ i, δ i ≠ 0 → l i = 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Pt N (kt K κ t) (fun i => d i + t * δ i) l := by
  obtain ⟨hl, hK, hd, hu, hA, h1, h2⟩ := h
  have Kc : ∀ r, Continuous fun t => kt K κ t r := fun r => by simp only [kt]; fun_prop
  have k0 : kt K κ 0 = K := by funext r; simp [kt]
  have dc : ∀ i, Continuous fun t : ℝ => d i + t * δ i := fun i => by fun_prop
  have d0 : (fun i => d i + 0 * δ i) = d := by funext i; simp
  have le0 : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have jc : ∀ z : Fin 3 → ℝ, Continuous fun t : ℝ => (jac N (kt K κ t) (fun i => d i + t * δ i) z).det := fun z => by
    have J : ∀ i j, Continuous fun t : ℝ => jac N (kt K κ t) (fun i => d i + t * δ i) z i j := fun i j => by
      simp only [jac]
      refine Continuous.add ?_ (continuous_finset_sum _ fun r _ => (Kc r).mul continuous_const)
      split
      · exact (dc i).neg
      · exact continuous_const
    simp only [Matrix.det_fin_three]
    exact ((((((((J 0 0).mul (J 1 1)).mul (J 2 2)).sub (((J 0 0).mul (J 1 2)).mul (J 2 1))).sub (((J 0 1).mul (J 1 0)).mul (J 2 2))).add
      (((J 0 1).mul (J 1 2)).mul (J 2 0))).add (((J 0 2).mul (J 1 0)).mul (J 2 1))).sub (((J 0 2).mul (J 1 1)).mul (J 2 0)))
  have E2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ r ∈ N, 0 < kt K κ t r := (eventually_all_finset N).2 fun r hr =>
    le0 ((Kc r).continuousAt.eventually (lt_mem_nhds (by show 0 < kt K κ 0 r; rw [k0]; exact hK r hr)))
  have E3 : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < d i + t * δ i := fun i => le0 ((dc i).continuousAt.eventually (lt_mem_nhds (by simpa using hd i)))
  have E4 : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < d i + t * δ i - SS N (kt K κ t) i := fun i => by
    have : Continuous fun t => SS N (kt K κ t) i := by simp only [SS]; exact continuous_finset_sum _ fun r _ => (Kc r).mul continuous_const
    exact le0 (((dc i).sub this).continuousAt.eventually (lt_mem_nhds (by show 0 < d i + 0 * δ i - SS N (kt K κ 0) i; rw [k0]; simpa using hu i)))
  have E5 : ∀ z : Fin 3 → ℝ, (jac N K d z).det < 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), (jac N (kt K κ t) (fun i => d i + t * δ i) z).det < 0 := fun z hz =>
    le0 ((jc z).continuousAt.eventually (gt_mem_nhds (by show (jac N (kt K κ 0) (fun i => d i + 0 * δ i) z).det < 0; rw [k0, d0]; exact hz)))
  filter_upwards [E2, eventually_all.2 E3, eventually_all.2 E4, E5 _ h1, E5 _ h2] with t a2 a3 a4 a5 a6
  refine ⟨hl, a2, a3, a4, fun i => ?_, a5, a6⟩
  have e1 : sA N (kt K κ t) l i = sA N K l i := sum_congr rfl fun r hr => by
    by_cases hr0 : κ r = 0
    · simp [kt, hr0]
    · rw [hκ r hr hr0]; ring
  rw [e1, hA]
  by_cases hi : δ i = 0
  · show _ = (d i + t * δ i) * (l i - 1); rw [hi]; ring
  · rw [hδ i hi]; ring

/-- An affine function with nonzero slope is nonzero for small `t > 0`. -/
lemma aff_ne {a b : ℝ} (hb : b ≠ 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t * b ≠ 0 := by
  by_cases ha : a = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [ha, zero_add]; exact mul_ne_zero (ne_of_gt ht) hb
  · have : Continuous fun t : ℝ => a + t * b := by fun_prop
    exact nhdsWithin_le_nhds (this.continuousAt.eventually_ne (by simpa using ha))
lemma ne_stay {a b : ℝ} (ha : a ≠ 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t * b ≠ 0 := by
  have : Continuous fun t : ℝ => a + t * b := by fun_prop
  exact nhdsWithin_le_nhds (this.continuousAt.eventually_ne (by simpa using ha))

end CSTR3.KB
