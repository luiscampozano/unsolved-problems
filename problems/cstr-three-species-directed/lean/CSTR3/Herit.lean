import CSTR3.Push

/-!
# Adding reactions keeps two stable states

If the two states differ in the three species and satisfy the Routh–Hurwitz inequalities, both states are kept fixed, every new reaction gets a small rate
constant `t`, and the inflows and outflows are recovered from the states.  Everything is continuous in `t` and all the conditions are strict.
Also: the checker of rational witnesses for a network given as a list of reactions.
-/

namespace CSTR3.KB

open Finset Filter Topology

/-- Two states that differ in the three species, with the Routh–Hurwitz inequalities. -/
def SB (N : Finset Rx) : Prop :=
  ∃ (K : Rx → ℝ) (u d l : Fin 3 → ℝ), (∀ r ∈ N, 0 < K r) ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < d i) ∧ (∀ i, 0 < l i) ∧ (∀ i, l i ≠ 1) ∧
    (∀ i, field N K u d (fun _ => 1) i = 0) ∧ (∀ i, field N K u d l i = 0) ∧ Hur (jac N K d fun _ => 1) ∧ Hur (jac N K d l)

lemma SB.bistable {N : Finset Rx} (h : SB N) : Bistable N := by
  obtain ⟨K, u, d, l, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨K, u, d, fun _ => 1, l, h1, h2, h3, fun _ => one_pos, h4, fun h => h5 0 (congrFun h 0).symm, h6, h7, stable_of_hur h8, stable_of_hur h9⟩

lemma hur_open {J : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (c : ∀ i j, Continuous fun t => J t i j) (h : Hur (J 0)) : ∀ᶠ t in 𝓝 (0 : ℝ), Hur (J t) := by
  obtain ⟨h1, h2, h3⟩ := h
  have := c 0 0; have := c 0 1; have := c 0 2; have := c 1 0; have := c 1 1; have := c 1 2; have := c 2 0; have := c 2 1; have := c 2 2
  refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
  · exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h1
  · exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h2
  · exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h3

/-- **Inheritance.** -/
theorem SB.mono {N M : Finset Rx} (h : SB N) (hs : N ⊆ M) : SB M := by
  classical
  obtain ⟨K, u, d, l, hK, hu, hd, hl, hne, f1, f2, H1, H2⟩ := h
  set k : ℝ → Rx → ℝ := fun t r => if r ∈ N then K r else t with hk
  have kc : ∀ r, Continuous fun t => k t r := fun r => by simp only [hk]; split <;> fun_prop
  have S0 : ∀ F : Rx → ℝ, ∑ r ∈ M, k 0 r * F r = ∑ r ∈ N, K r * F r := fun F => by
    rw [← sum_subset hs fun r _ hr => by simp [hk, hr]]
    exact sum_congr rfl fun r hr => by simp [hk, hr]
  have sA0 : ∀ i, sA M (k 0) l i = sA N K l i := fun i => by simp only [sA, mul_assoc]; exact S0 _
  have SS0 : ∀ i, SS M (k 0) i = SS N K i := fun i => S0 _
  have ne : ∀ i, l i - 1 ≠ 0 := fun i => sub_ne_zero.2 (hne i)
  have ud : ∀ i, u i = d i - SS N K i := fun i => by have := f1 i; rw [field_one] at this; linarith
  have hA : ∀ i, sA N K l i = d i * (l i - 1) := fun i => by have := f2 i; rw [field_l, ud] at this; linarith
  set D : ℝ → Fin 3 → ℝ := fun t i => sA M (k t) l i / (l i - 1) with hD
  have Dc : ∀ i, Continuous fun t => D t i := fun i => by
    simp only [hD, sA]; exact (continuous_finset_sum _ fun r _ => ((kc r).mul continuous_const).mul continuous_const).div_const _
  have SSc : ∀ i, Continuous fun t => SS M (k t) i := fun i => by simp only [SS]; exact continuous_finset_sum _ fun r _ => (kc r).mul continuous_const
  have D0 : D 0 = d := by funext i; simp only [hD]; rw [sA0, hA]; exact mul_div_cancel_right₀ _ (ne i)
  have J0 : ∀ z, jac M (k 0) (D 0) z = jac N K d z := fun z => by
    ext i j; rw [D0, jac, jac, S0 fun r => dmono z r.1 j * dl r i]
  have Jc : ∀ z i j, Continuous fun t => jac M (k t) (D t) z i j := fun z i j => by
    simp only [jac]
    refine Continuous.add ?_ (continuous_finset_sum _ fun r _ => (kc r).mul continuous_const)
    split
    · exact (Dc i).neg
    · exact continuous_const
  have le0 : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have E3 : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < D t i := fun i => le0 ((Dc i).continuousAt.eventually (lt_mem_nhds (by show 0 < D 0 i; rw [D0]; exact hd i)))
  have E4 : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < D t i - SS M (k t) i := fun i =>
    le0 (((Dc i).sub (SSc i)).continuousAt.eventually (lt_mem_nhds (by show 0 < D 0 i - SS M (k 0) i; rw [D0, SS0, ← ud]; exact hu i)))
  have E5 : ∀ᶠ t in 𝓝[>] (0 : ℝ), Hur (jac M (k t) (D t) fun _ => 1) := le0 (hur_open (Jc fun _ => 1) (by rw [J0]; exact H1))
  have E6 : ∀ᶠ t in 𝓝[>] (0 : ℝ), Hur (jac M (k t) (D t) l) := le0 (hur_open (Jc l) (by rw [J0]; exact H2))
  have E1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, a3, a4, a5, a6⟩ := (E1.and
    ((eventually_all.2 E3).and ((eventually_all.2 E4).and (E5.and E6)))).exists
  refine ⟨k t, fun i => D t i - SS M (k t) i, D t, l, fun r hr => ?_, a4, a3, hl, hne, fun i => by rw [field_one]; ring, fun i => ?_, a5, a6⟩
  · simp only [hk]; split
    · exact hK r ‹_›
    · exact ht
  · rw [field_l, ← (div_mul_cancel₀ (sA M (k t) l i) (ne i))]; simp only [hD]; ring

/-! ## Witnesses -/

/-- A network given by the numbers of its reactions. -/
def netL (L : List ℕ) : Finset Rx := (L.map rxi).toFinset

/-- Second state (the first is `(1,1,1)`), inflow, outflow, rate constants with the numbers of the reactions. -/
structure W3 where
  y : Fin 3 → ℚ
  u : Fin 3 → ℚ
  d : Fin 3 → ℚ
  L : QL

def W3.OK (w : W3) : Prop :=
  (∀ t ∈ w.L, 0 < t.2) ∧ (∀ i, 0 < w.u i ∧ 0 < w.d i ∧ 0 < w.y i) ∧ w.y 0 ≠ 1 ∧
  (∀ i, qF w.L w.u w.d (fun _ => 1) i = 0 ∧ qF w.L w.u w.d w.y i = 0) ∧
  Hur (qJ w.L w.d fun _ => 1) ∧ Hur (qJ w.L w.d w.y)
instance (w : W3) : Decidable w.OK := by unfold W3.OK; infer_instance

theorem W3.states {w : W3} (h : w.OK) : ∃ K : Rx → ℝ, (∀ r ∈ netL (w.L.map Prod.fst), 0 < K r) ∧
    (∀ i, field (netL (w.L.map Prod.fst)) K (fun i => (w.u i : ℝ)) (fun i => (w.d i : ℝ)) (fun _ => 1) i = 0) ∧
    (∀ i, field (netL (w.L.map Prod.fst)) K (fun i => (w.u i : ℝ)) (fun i => (w.d i : ℝ)) (fun i => (w.y i : ℝ)) i = 0) ∧
    Hur (jac (netL (w.L.map Prod.fst)) K (fun i => (w.d i : ℝ)) fun _ => 1) ∧ Hur (jac (netL (w.L.map Prod.fst)) K (fun i => (w.d i : ℝ)) fun i => (w.y i : ℝ)) := by
  obtain ⟨hk, hp, hy, hF, H1, H2⟩ := h
  have hN : netL (w.L.map Prod.fst) = (w.L.map fun t => rxi t.1).toFinset := by rw [netL, List.map_map]; rfl
  have hm : ∀ t ∈ w.L, rxi t.1 ∈ netL (w.L.map Prod.fst) := fun t ht => by
    rw [hN, List.mem_toFinset]; exact List.mem_map_of_mem (f := fun t => rxi t.1) ht
  have one : (fun _ : Fin 3 => (1 : ℝ)) = fun i => (((fun _ => 1 : Fin 3 → ℚ) i : ℚ) : ℝ) := by funext i; simp
  refine ⟨KQ w.L, fun r hr => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · rw [hN, List.mem_toFinset] at hr
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hr
    exact KQ_pos w.L hk r ⟨t, ht, e⟩
  · rw [one, field_q w.L w.u w.d _ i hm, (hF i).1, Rat.cast_zero]
  · rw [field_q w.L w.u w.d w.y i hm, (hF i).2, Rat.cast_zero]
  · rw [one]; exact hur_q (fun i j => jac_q w.L w.d _ i j hm) H1
  · exact hur_q (fun i j => jac_q w.L w.d w.y i j hm) H2

/-- An accepted witness proves that the network is bistable. -/
theorem bistable_of_w3 {w : W3} (h : w.OK) : Bistable (netL (w.L.map Prod.fst)) := by
  obtain ⟨K, a, b, c, e, f⟩ := W3.states h
  obtain ⟨_, hp, hy, _⟩ := h
  refine ⟨K, _, _, _, _, a, fun i => Rat.cast_pos.2 (hp i).1, fun i => Rat.cast_pos.2 (hp i).2.1, fun _ => one_pos,
    fun i => Rat.cast_pos.2 (hp i).2.2, fun h => hy ?_, b, c, stable_of_hur e, stable_of_hur f⟩
  have := congrFun h 0; exact_mod_cast this.symm

/-- If moreover the two states differ in the three species, every larger network is bistable. -/
theorem sb_of_w3 {w : W3} (h : w.OK) (h1 : ∀ i, w.y i ≠ 1) : SB (netL (w.L.map Prod.fst)) := by
  obtain ⟨K, a, b, c, e, f⟩ := W3.states h
  obtain ⟨_, hp, _, _⟩ := h
  exact ⟨K, _, _, _, a, fun i => Rat.cast_pos.2 (hp i).1, fun i => Rat.cast_pos.2 (hp i).2.1, fun i => Rat.cast_pos.2 (hp i).2.2,
    fun i h => h1 i (by exact_mod_cast h), b, c, e, f⟩

end CSTR3.KB
