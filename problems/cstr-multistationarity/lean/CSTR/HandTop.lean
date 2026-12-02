import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Order.Filter.Basic
open Set Filter Topology
namespace CSTR

/-- A function whose derivative is positive at each of its zeros in `[a, b]` cannot vanish at both ends. -/
theorem one_crossing (f f' : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hpos : ∀ t ∈ Icc a b, f t = 0 → 0 < f' t) (ha : f a = 0) (hb : f b = 0) : False := by
  have hcont : ContinuousOn f (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  -- near a zero `c` with positive slope: f < 0 just left of c, f > 0 just right of c
  have left : ∀ c ∈ Icc a b, f c = 0 → ∀ᶠ t in 𝓝[<] c, f t < 0 := by
    intro c hc h0
    have := (hd c hc).tendsto_slope_zero_left
    have h2 : ∀ᶠ s in 𝓝[<] (0:ℝ), 0 < s⁻¹ • (f (c + s) - f c) := this.eventually (lt_mem_nhds (hpos c hc h0))
    have h3 : ∀ᶠ s in 𝓝[<] (0:ℝ), f (c + s) < 0 := by
      filter_upwards [h2, self_mem_nhdsWithin] with s hs hs0
      simp only [smul_eq_mul, h0, sub_zero] at hs
      have hs0' : s < 0 := hs0
      by_contra hc'; push Not at hc'
      have : s⁻¹ * f (c + s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hs0'.le) hc'
      linarith
    have hm : Tendsto (fun t => t - c) (𝓝[<] c) (𝓝[<] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun t : ℝ => t - c) (𝓝 c) (𝓝 0) := by simpa using (tendsto_id (x := 𝓝 c)).sub_const c
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_neg.mpr (show t < c from ht)
    filter_upwards [hm.eventually h3] with t ht; simpa using ht
  have right : ∀ c ∈ Icc a b, f c = 0 → ∀ᶠ t in 𝓝[>] c, 0 < f t := by
    intro c hc h0
    have := (hd c hc).tendsto_slope_zero_right
    have h2 : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s⁻¹ • (f (c + s) - f c) := this.eventually (lt_mem_nhds (hpos c hc h0))
    have h3 : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < f (c + s) := by
      filter_upwards [h2, self_mem_nhdsWithin] with s hs hs0
      simp only [smul_eq_mul, h0, sub_zero] at hs
      have hs0' : 0 < s := hs0
      exact pos_of_mul_pos_right hs (inv_pos.mpr hs0').le
    have hm : Tendsto (fun t => t - c) (𝓝[>] c) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun t : ℝ => t - c) (𝓝 c) (𝓝 0) := by simpa using (tendsto_id (x := 𝓝 c)).sub_const c
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_pos.mpr (show c < t from ht)
    filter_upwards [hm.eventually h3] with t ht; simpa using ht
  -- S = points of (a, b] where f ≤ 0; it contains b; c = inf S
  set S := {t ∈ Ioc a b | f t ≤ 0} with hS
  have hbS : b ∈ S := ⟨⟨hab, le_rfl⟩, hb.le⟩
  have hSbdd : BddBelow S := ⟨a, fun t ht => ht.1.1.le⟩
  set c := sInf S
  have hca : a ≤ c := le_csInf ⟨b, hbS⟩ (fun t ht => ht.1.1.le)
  have hcb : c ≤ b := csInf_le hSbdd hbS
  -- f > 0 on (a, a + ε): so c > a
  obtain ⟨ε, hε, hεf⟩ : ∃ ε > 0, ∀ t, a < t → t < a + ε → 0 < f t := by
    have := right a ⟨le_rfl, hab.le⟩ ha
    rcases (Metric.nhdsWithin_basis_ball.eventually_iff).1 this with ⟨ε, hε, h⟩
    refine ⟨ε, hε, fun t h1 h2 => h ⟨?_, h1⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hca' : a < c := by
    have : a + min ε (b - a) / 2 ≤ c := by
      refine le_csInf ⟨b, hbS⟩ (fun t ht => ?_)
      by_contra hlt; push Not at hlt
      have := hεf t ht.1.1 (by have := min_le_left ε (b - a); linarith)
      linarith [ht.2]
    have : 0 < min ε (b - a) := lt_min hε (by linarith)
    linarith
  have hcI : c ∈ Icc a b := ⟨hca, hcb⟩
  -- f ≥ 0 on (a, c)
  have hpos_left : ∀ t, a < t → t < c → 0 ≤ f t := by
    intro t h1 h2; by_contra h; push Not at h
    have : c ≤ t := csInf_le hSbdd ⟨⟨h1, by linarith⟩, h.le⟩
    linarith
  -- f c ≤ 0 (c is a limit of points of the closed set {f ≤ 0} ∩ [c, b])
  have hfc_le : f c ≤ 0 := by
    have hcl : IsClosed (Icc a b ∩ f ⁻¹' Iic 0) := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hsub : S ⊆ Icc a b ∩ f ⁻¹' Iic 0 := fun t ht => ⟨⟨ht.1.1.le, ht.1.2⟩, ht.2⟩
    have : c ∈ closure S := csInf_mem_closure ⟨b, hbS⟩ hSbdd
    exact (hcl.closure_subset_iff.2 hsub this).2
  -- f c ≥ 0 by continuity from the left
  have hfc_ge : 0 ≤ f c := by
    have hcw : ContinuousWithinAt f (Ioo a c) c :=
      ((hd c hcI).continuousAt).continuousWithinAt
    have hne : (𝓝[Ioo a c] c).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hca'.ne]; exact ⟨hca'.le, le_rfl⟩
    exact ge_of_tendsto hcw (eventually_nhdsWithin_of_forall fun t ht => hpos_left t ht.1 ht.2)
  have hfc : f c = 0 := le_antisymm hfc_le hfc_ge
  -- but f < 0 just left of c, contradicting f ≥ 0 on (a, c)
  have := left c hcI hfc
  have hmem : Ioo a c ∈ 𝓝[<] c := Ioo_mem_nhdsLT hca'
  obtain ⟨t, ht1, ht2⟩ := (this.and (mem_of_superset hmem fun t ht => ht)).exists
  linarith [hpos_left t ht2.1 ht2.2]
end CSTR
