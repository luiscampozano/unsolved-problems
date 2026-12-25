import CSTR3.Bad
import CSTR3.Main
import CSTR3.Min
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.Basic

/-!
# From a bistable network to an open cone of ratios

`BadS N l`: the network has the steady states `(1,1,1)` and `l`, and both Jacobian determinants are negative.  Two stable steady states give
it by scaling (`badS_of_bistable`); it is invariant under permutations of the species (`BadS.perm`).  If no `l_i` is `1`, the ratio can be
moved a little, so it may be assumed to lie in an open cone (`Bad.push`).  If the network does not change a species, that species can be
removed from its reactions (`inert`).
-/

namespace CSTR3.KB

open Finset

def BadS (N : Finset Rx) (l : Fin 3 → ℝ) : Prop :=
  ∃ (K : Rx → ℝ) (u d : Fin 3 → ℝ), (∀ r ∈ N, 0 < K r) ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < d i) ∧
    (∀ i, field N K u d (fun _ => 1) i = 0) ∧ (∀ i, field N K u d l i = 0) ∧ (jac N K d fun _ => 1).det < 0 ∧ (jac N K d l).det < 0

lemma BadS.bad {N : Finset Rx} {l : Fin 3 → ℝ} (h : BadS N l) : Bad N l := by
  obtain ⟨K, u, d, hK, hu, hd, h1, h2, h3, h4⟩ := h
  refine ⟨K, u, d, hK, hu, hd, fun i => ?_, fun i => ?_, h3, h4⟩
  · have a := h1 i; have b := h2 i
    simp only [field, mono_one, mul_one] at a b
    have e : sA N K l i = ∑ r ∈ N, K r * mono l r.1 * dl r i - ∑ r ∈ N, K r * dl r i := by
      rw [sA, ← sum_sub_distrib]; exact sum_congr rfl fun r _ => by ring
    rw [e]; linear_combination b - a
  · have a := h1 i; have b := h2 i
    simp only [field, mono_one, mul_one] at a b
    have e : sB N K l i = ∑ r ∈ N, K r * mono l r.1 * dl r i - (∑ r ∈ N, K r * dl r i) * l i := by
      rw [sB, sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun r _ => by ring
    rw [e]; linear_combination b - a * l i

lemma pw1 (l x : ℝ) (a : ℕ) : (a : ℝ) * (l * x) ^ (a - 1) * x = x ^ a * (a * l ^ (a - 1)) := by
  cases a with
  | zero => simp
  | succ a => simp only [Nat.add_sub_cancel, mul_pow, pow_succ]; ring

lemma dmono_scale (l x : Fin 3 → ℝ) (c : Cx) (j : Fin 3) : dmono (fun i => l i * x i) c j * x j = mono x c * dmono l c j := by
  have h0 := pw1 (l 0) (x 0) c.1
  have h1 := pw1 (l 1) (x 1) c.2.1
  have h2 := pw1 (l 2) (x 2) c.2.2
  fin_cases j <;> simp only [dmono, mono, Fin.prod_univ_three, co, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_pow]
  · rw [mul_pow] at h0; linear_combination (l 1 ^ c.2.1 * x 1 ^ c.2.1 * (l 2 ^ c.2.2 * x 2 ^ c.2.2)) * h0
  · rw [mul_pow] at h1; linear_combination (l 0 ^ c.1 * x 0 ^ c.1 * (l 2 ^ c.2.2 * x 2 ^ c.2.2)) * h1
  · rw [mul_pow] at h2; linear_combination (l 0 ^ c.1 * x 0 ^ c.1 * (l 1 ^ c.2.1 * x 1 ^ c.2.1)) * h2

lemma jac_scale {N : Finset Rx} {k : Rx → ℝ} {d l x : Fin 3 → ℝ} (i j : Fin 3) :
    jac N (fun r => k r * mono x r.1) (fun i => d i * x i) l i j = jac N k d (fun i => l i * x i) i j * x j := by
  simp only [jac, add_mul, sum_mul]
  congr 1
  · split
    · rename_i h; subst h; ring
    · ring
  · exact sum_congr rfl fun r _ => by have := dmono_scale l x r.1 j; linear_combination (-(k r * dl r i)) * this

lemma det_scale {A B : Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ} (h : ∀ i j, A i j = B i j * x j) : A.det = B.det * (x 0 * x 1 * x 2) := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp only [h]; ring

lemma badS_of_states {N : Finset Rx} {k : Rx → ℝ} {u d x y : Fin 3 → ℝ} (hk : ∀ r ∈ N, 0 < k r) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i)
    (hx : ∀ i, 0 < x i) (hfx : ∀ i, field N k u d x i = 0) (hfy : ∀ i, field N k u d y i = 0) (sx : (jac N k d x).det < 0)
    (sy : (jac N k d y).det < 0) : BadS N fun i => y i / x i := by
  have hy : (fun i => (y i / x i) * x i) = y := by funext i; exact div_mul_cancel₀ _ (hx i).ne'
  have h1 : (fun i => (1 : ℝ) * x i) = x := by funext i; ring
  have P : 0 < x 0 * x 1 * x 2 := mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)
  have F : ∀ (l : Fin 3 → ℝ) i, field N (fun r => k r * mono x r.1) u (fun i => d i * x i) l i = field N k u d (fun i => l i * x i) i := fun l i => by
    simp only [field, mono_mul]
    congr 1
    · ring
    · exact sum_congr rfl fun r _ => by ring
  refine ⟨fun r => k r * mono x r.1, u, fun i => d i * x i, fun r hr => mul_pos (hk r hr) (mono_pos hx _), hu, fun i => mul_pos (hd i) (hx i),
    fun i => by rw [F, h1]; exact hfx i, fun i => by rw [F, hy]; exact hfy i, ?_, ?_⟩
  · have := det_scale (A := jac N (fun r => k r * mono x r.1) (fun i => d i * x i) fun _ => 1) (x := x) fun i j => jac_scale (k := k) (d := d) i j
    rw [this, h1]; exact mul_neg_of_neg_of_pos sx P
  · have := det_scale (A := jac N (fun r => k r * mono x r.1) (fun i => d i * x i) fun i => y i / x i) (x := x) fun i j => jac_scale (k := k) (d := d) i j
    rw [this, hy]; exact mul_neg_of_neg_of_pos sy P

/-! ## Permutations -/

lemma dmono_pm (s : Equiv.Perm (Fin 3)) (z : Fin 3 → ℝ) (c : Cx) (j : Fin 3) : dmono (z ∘ s) (pm s c) j = dmono z c (s j) := by
  obtain ⟨t, ht, rfl⟩ := perms_all s
  interval_cases t <;> fin_cases j <;> simp only [perms, dmono, pm, co, Function.comp, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, List.getD_cons_zero, List.getD_cons_succ, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

lemma field_pm (N : Finset Rx) (K : Rx → ℝ) (u d z : Fin 3 → ℝ) (s : Equiv.Perm (Fin 3)) (i : Fin 3) :
    field (N.image (pmr s)) (fun r => K (pmr s⁻¹ r)) (u ∘ s) (d ∘ s) (z ∘ s) i = field N K u d z (s i) := by
  have back : ∀ r, pmr s⁻¹ (pmr s r) = r := fun r => by rw [pmr_pmr, mul_inv_cancel, pmr_one]
  rw [field, field, sum_image fun a _ b _ h => pmr_inj s h]
  congr 1
  exact sum_congr rfl fun r _ => by rw [back, dl_pmr, show (pmr s r).1 = pm s r.1 from rfl, mono_pm]

lemma jac_pm (N : Finset Rx) (K : Rx → ℝ) (d z : Fin 3 → ℝ) (s : Equiv.Perm (Fin 3)) :
    (jac (N.image (pmr s)) (fun r => K (pmr s⁻¹ r)) (d ∘ s) (z ∘ s)).det = (jac N K d z).det := by
  have back : ∀ r, pmr s⁻¹ (pmr s r) = r := fun r => by rw [pmr_pmr, mul_inv_cancel, pmr_one]
  rw [← Matrix.det_submatrix_equiv_self s (jac N K d z)]
  congr 1
  ext i j
  rw [Matrix.submatrix_apply, jac, jac, sum_image fun a _ b _ h => pmr_inj s h]
  congr 1
  · by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg fun h' => h (s.injective h')]
  · exact sum_congr rfl fun r _ => by rw [back, dl_pmr, show (pmr s r).1 = pm s r.1 from rfl, dmono_pm]

lemma BadS.perm {N : Finset Rx} {l : Fin 3 → ℝ} (h : BadS N l) (s : Equiv.Perm (Fin 3)) : BadS (N.image (pmr s)) (l ∘ s) := by
  obtain ⟨K, u, d, hK, hu, hd, h1, h2, h3, h4⟩ := h
  have back : ∀ r, pmr s⁻¹ (pmr s r) = r := fun r => by rw [pmr_pmr, mul_inv_cancel, pmr_one]
  refine ⟨fun r => K (pmr s⁻¹ r), u ∘ s, d ∘ s, fun r hr => ?_, fun i => hu _, fun i => hd _, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · obtain ⟨r0, h0, rfl⟩ := mem_image.1 hr
    simpa only [back] using hK r0 h0
  · exact (field_pm N K u d (fun _ => 1) s i).trans (h1 _)
  · exact (field_pm N K u d l s i).trans (h2 _)
  · have := jac_pm N K d (fun _ => 1) s
    rw [show (fun _ => (1 : ℝ)) ∘ s = fun _ => 1 from rfl] at this
    rw [this]; exact h3
  · rw [jac_pm]; exact h4

/-- **Reduction.**  A bistable network has, after a permutation of the species, sorted ratios `l` with `BadS`. -/
theorem sorted_of_bistable {N : Finset Rx} (h : Bistable N) : ∃ (s : Equiv.Perm (Fin 3)) (l : Fin 3 → ℝ), (∀ i, 0 < l i) ∧ l ≠ (fun _ => 1) ∧
    l 1 ≤ l 0 ∧ l 2 ≤ l 1 ∧ 1 ≤ l 1 ∧ BadS (N.image (pmr s)) l := by
  obtain ⟨k, u, d, x, y, hk, hu, hd, hx, hy, hxy, hfx, hfy, sx, sy⟩ := h
  have go : ∀ {x y : Fin 3 → ℝ}, (∀ i, 0 < x i) → (∀ i, 0 < y i) → x ≠ y → (∀ i, field N k u d x i = 0) →
      (∀ i, field N k u d y i = 0) → (jac N k d x).det < 0 → (jac N k d y).det < 0 → ∀ s : Equiv.Perm (Fin 3), y (s 1) / x (s 1) ≤ y (s 0) / x (s 0) →
      y (s 2) / x (s 2) ≤ y (s 1) / x (s 1) → 1 ≤ y (s 1) / x (s 1) → ∃ (s : Equiv.Perm (Fin 3)) (l : Fin 3 → ℝ), (∀ i, 0 < l i) ∧ l ≠ (fun _ => 1) ∧
    l 1 ≤ l 0 ∧ l 2 ≤ l 1 ∧ 1 ≤ l 1 ∧ BadS (N.image (pmr s)) l := by
    intro x y hx hy hxy hfx hfy sx sy s h1 h2 h3
    refine ⟨s, _, fun i => div_pos (hy (s i)) (hx (s i)), fun h => hxy ?_, h1, h2, h3, (badS_of_states hk hu hd hx hfx hfy sx sy).perm s⟩
    funext i
    have := congrFun h (s⁻¹ i)
    change y (s (s⁻¹ i)) / x (s (s⁻¹ i)) = 1 at this
    rw [show s (s⁻¹ i) = i from s.apply_symm_apply i] at this
    exact ((div_eq_one_iff_eq (hx i).ne').1 this).symm
  have dx := sx.det_neg
  have dy := sy.det_neg
  obtain ⟨s, h1, h2⟩ := exists_sort fun i => y i / x i
  rcases le_total 1 (y (s 1) / x (s 1)) with h | h
  · exact go hx hy hxy hfx hfy dx dy s h1 h2 h
  · have inv : ∀ i j, y i / x i ≤ y j / x j → x j / y j ≤ x i / y i := fun i j h => by
      rw [div_le_div_iff₀ (hx _) (hx _)] at h; rw [div_le_div_iff₀ (hy _) (hy _)] <;> linarith
    have sw : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    refine go hy hx hxy.symm hfy hfx dy dx (s * Equiv.swap 0 2) ?_ ?_ ?_
    · simpa [sw] using inv _ _ h2
    · simpa [sw] using inv _ _ h1
    · have : 1 ≤ x (s 1) / y (s 1) := by rw [one_le_div (hy _)]; rwa [div_le_one (hx _)] at h
      simpa [sw] using this

/-! ## Moving the ratio into an open cone -/

lemma mono_cont (c : Cx) : Continuous fun z : Fin 3 → ℝ => mono z c := by unfold mono; fun_prop
lemma dmono_cont (c : Cx) (j : Fin 3) : Continuous fun z : Fin 3 → ℝ => dmono z c j := by
  fin_cases j <;> simp only [dmono, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

lemma det_cont {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (h : ∀ i j, ContinuousAt (fun t => f t i j) 0) : ContinuousAt (fun t => (f t).det) 0 := by
  simp only [Matrix.det_fin_three]
  have := h 0 0; have := h 0 1; have := h 0 2; have := h 1 0; have := h 1 1; have := h 1 2; have := h 2 0; have := h 2 1; have := h 2 2
  fun_prop

theorem Bad.push {N : Finset Rx} {R : List ℤ} {c : ℕ → ℝ} {l : Fin 3 → ℝ} (hl : ∀ i : Fin 3, l i = lR R c i.val) (hne : ∀ i, l i ≠ 1) (hc : ∀ h, 0 ≤ c h)
    (h : Bad N l) : ∃ c' : ℕ → ℝ, (∀ h, 0 < c' h) ∧ Bad N fun i : Fin 3 => lR R c' i.val := by
  obtain ⟨K, u, d, hK, hu, hd, hA, hB, h1, h2⟩ := h
  set L : ℝ → Fin 3 → ℝ := fun t i => lR R (fun h => c h + t) i.val with hL
  have L0 : L 0 = l := by funext i; simp only [hL, add_zero]; exact (hl i).symm
  have Lc : Continuous L := by
    refine continuous_pi fun i => ?_
    simp only [hL, lR]; fun_prop
  have Li : ∀ i, Continuous fun t => L t i := fun i => (continuous_apply i).comp Lc
  have sAc : ∀ i, Continuous fun t => sA N K (L t) i := fun i => by
    simp only [sA]; exact continuous_finset_sum _ fun r _ => continuous_const.mul (((mono_cont r.1).comp Lc).sub continuous_const)
  have sBc : ∀ i, Continuous fun t => sB N K (L t) i := fun i => by
    simp only [sB]; exact continuous_finset_sum _ fun r _ => continuous_const.mul (((mono_cont r.1).comp Lc).sub (Li i))
  set D : ℝ → Fin 3 → ℝ := fun t i => sA N K (L t) i / (L t i - 1) with hD
  set U : ℝ → Fin 3 → ℝ := fun t i => sB N K (L t) i / (L t i - 1) with hU
  have ne0 : ∀ i, L 0 i - 1 ≠ 0 := fun i => by rw [L0]; exact sub_ne_zero.2 (hne i)
  have Dc : ∀ i, ContinuousAt (fun t => D t i) 0 := fun i => (sAc i).continuousAt.div ((Li i).sub continuous_const).continuousAt (ne0 i)
  have Uc : ∀ i, ContinuousAt (fun t => U t i) 0 := fun i => (sBc i).continuousAt.div ((Li i).sub continuous_const).continuousAt (ne0 i)
  have D0 : D 0 = d := by funext i; simp only [hD]; rw [L0, hA]; exact mul_div_cancel_right₀ _ (sub_ne_zero.2 (hne i))
  have U0 : U 0 = u := by funext i; simp only [hU]; rw [L0, hB]; exact mul_div_cancel_right₀ _ (sub_ne_zero.2 (hne i))
  have jc : ∀ z : ℝ → Fin 3 → ℝ, Continuous z → ContinuousAt (fun t => (jac N K (D t) (z t)).det) 0 := fun z hz => det_cont fun i j => by
    simp only [jac]
    refine ContinuousAt.add ?_ (continuous_finset_sum _ fun r _ => continuous_const.mul (((dmono_cont r.1 j).comp hz).mul continuous_const)).continuousAt
    split
    · exact (Dc i).neg
    · exact continuousAt_const
  have E1 : ∀ i, ∀ᶠ t in nhds (0 : ℝ), L t i - 1 ≠ 0 := fun i => ((Li i).sub continuous_const).continuousAt.eventually_ne (ne0 i)
  have E2 : ∀ i, ∀ᶠ t in nhds (0 : ℝ), 0 < D t i := fun i => (Dc i).eventually (lt_mem_nhds (show 0 < D 0 i by rw [D0]; exact hd i))
  have E3 : ∀ i, ∀ᶠ t in nhds (0 : ℝ), 0 < U t i := fun i => (Uc i).eventually (lt_mem_nhds (show 0 < U 0 i by rw [U0]; exact hu i))
  have E4 : ∀ᶠ t in nhds (0 : ℝ), (jac N K (D t) fun _ => 1).det < 0 := (jc (fun _ _ => 1) continuous_const).eventually (gt_mem_nhds (show (jac N K (D 0) fun _ => 1).det < 0 by rw [D0]; exact h1))
  have E5 : ∀ᶠ t in nhds (0 : ℝ), (jac N K (D t) (L t)).det < 0 := (jc L Lc).eventually (gt_mem_nhds (show (jac N K (D 0) (L 0)).det < 0 by rw [D0, L0]; exact h2))
  have E := (((Filter.eventually_all.2 E1).and (Filter.eventually_all.2 E2)).and (Filter.eventually_all.2 E3)).and (E4.and E5)
  obtain ⟨t, ⟨⟨⟨a1, a2⟩, a3⟩, a4, a5⟩, t0⟩ := ((E.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
  exact ⟨fun h => c h + t, fun h => add_pos_of_nonneg_of_pos (hc h) t0, K, U t, D t, hK, a3, a2, fun i => (div_mul_cancel₀ _ (a1 i)).symm,
    fun i => (div_mul_cancel₀ _ (a1 i)).symm, a4, a5⟩

/-! ## A species that does not change -/

/-- Remove species `e` from a complex. -/
def rem (e : Fin 3) (c : Cx) : Cx := match e with
  | 0 => (0, c.2.1, c.2.2)
  | 1 => (c.1, 0, c.2.2)
  | 2 => (c.1, c.2.1, 0)
def remr (e : Fin 3) (r : Rx) : Rx := (rem e r.1, rem e r.2)

lemma rem_mono {e : Fin 3} {z : Fin 3 → ℝ} (h : z e = 1) (c : Cx) : mono z (rem e c) = mono z c := by
  fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h <;> simp [mono, Fin.prod_univ_three, rem, co, h]
lemma rem_dmono {e : Fin 3} {z : Fin 3 → ℝ} (h : z e = 1) (c : Cx) {j : Fin 3} (hj : j ≠ e) : dmono z (rem e c) j = dmono z c j := by
  fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h hj <;> fin_cases j <;>
    first
      | exact absurd rfl hj
      | simp [dmono, rem, h]
lemma rem_dl {e : Fin 3} {r : Rx} (h : dl r e = 0) (i : Fin 3) : dl (remr e r) i = dl r i := by
  by_cases hi : i = e
  · subst hi; rw [h]; fin_cases i <;> simp [dl, remr, rem, co]
  · fin_cases e <;> fin_cases i <;>
      first
        | exact absurd rfl hi
        | simp [dl, remr, rem, co]

lemma det_inert {A B : Matrix (Fin 3) (Fin 3) ℝ} (e : Fin 3) (h1 : ∀ j, j ≠ e → A e j = 0) (h2 : ∀ j, j ≠ e → B e j = 0) (h : A e e = B e e)
    (h3 : ∀ i j, j ≠ e → A i j = B i j) : A.det = B.det := by
  fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h h1 h2 h3 <;>
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
  · rw [h1 1 (by decide), h1 2 (by decide), h2 1 (by decide), h2 2 (by decide), h, h3 1 1 (by decide), h3 1 2 (by decide), h3 2 1 (by decide), h3 2 2 (by decide)]; ring
  · rw [h1 0 (by decide), h1 2 (by decide), h2 0 (by decide), h2 2 (by decide), h, h3 0 0 (by decide), h3 0 2 (by decide), h3 2 0 (by decide), h3 2 2 (by decide)]; ring
  · rw [h1 0 (by decide), h1 1 (by decide), h2 0 (by decide), h2 1 (by decide), h, h3 0 0 (by decide), h3 0 1 (by decide), h3 1 0 (by decide), h3 1 1 (by decide)]; ring

/-- **Inert species.**  If no reaction changes species `e` and, without it, all the bimolecular reactants are the same complex, there are no
two steady states with negative determinants. -/
theorem inert {N : Finset Rx} (e : Fin 3) (hN : ∀ r ∈ N, IsRx (remr e r)) (h0 : ∀ r ∈ N, dl r e = 0) (hi : Set.InjOn (remr e) N) (c : Cx)
    (h1 : ∀ r ∈ N, size (rem e r.1) = 2 → rem e r.1 = c) {l : Fin 3 → ℝ} (hl : l ≠ fun _ => 1) : ¬ BadS N l := by
  rintro ⟨K, u, d, hK, hu, hd, f1, f2, d1, d2⟩
  have F : ∀ z, field N K u d z e = u e - d e * z e := fun z => by
    rw [field, sum_eq_zero fun r hr => by rw [h0 r hr, mul_zero], add_zero]
  have a := f1 e; have b := f2 e
  rw [F] at a b
  have le : l e = 1 := by
    have : d e * (l e - 1) = 0 := by linear_combination a - b
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (hd e).ne')
  set K' : Rx → ℝ := fun r => K (Function.invFunOn (remr e) N r) with hK'
  have kk : ∀ r ∈ N, K' (remr e r) = K r := fun r hr => by rw [hK']; exact congrArg K (hi.leftInvOn_invFunOn hr)
  have S : ∀ f : Rx → ℝ, ∑ r ∈ N.image (remr e), f r = ∑ r ∈ N, f (remr e r) := fun f => sum_image fun a ha b hb h => hi ha hb h
  have F' : ∀ z : Fin 3 → ℝ, z e = 1 → ∀ i, field (N.image (remr e)) K' u d z i = field N K u d z i := fun z hz i => by
    rw [field, field, S]; congr 1
    exact sum_congr rfl fun r hr => by rw [kk r hr, rem_dl (h0 r hr), show (remr e r).1 = rem e r.1 from rfl, rem_mono hz]
  have J' : ∀ z : Fin 3 → ℝ, z e = 1 → (jac (N.image (remr e)) K' d z).det = (jac N K d z).det := fun z hz => by
    have z0 : ∀ j, ∑ r ∈ N, K r * (dmono z r.1 j * dl r e) = 0 := fun j => sum_eq_zero fun r hr => by rw [h0 r hr]; ring
    have z1 : ∀ j, ∑ r ∈ N, K' (remr e r) * (dmono z (remr e r).1 j * dl (remr e r) e) = 0 := fun j => sum_eq_zero fun r hr => by
      rw [rem_dl (h0 r hr), h0 r hr]; ring
    refine det_inert e (fun j hj => ?_) (fun j hj => ?_) ?_ fun i j hj => ?_
    · rw [jac, S, z1, if_neg hj.symm, add_zero]
    · rw [jac, z0, if_neg hj.symm, add_zero]
    · rw [jac, jac, S, z0, z1]
    · rw [jac, jac, S]; congr 1
      exact sum_congr rfl fun r hr => by rw [kk r hr, rem_dl (h0 r hr), show (remr e r).1 = rem e r.1 from rfl, rem_dmono hz _ hj]
  have := one_source (N := N.image (remr e)) (fun r hr => by obtain ⟨a, ha, rfl⟩ := mem_image.1 hr; exact hN a ha) c
    (fun r hr => by obtain ⟨a, ha, rfl⟩ := mem_image.1 hr; exact h1 a ha) (x := fun _ => 1) (y := l) (k := K') (u := u) (d := d) hl.symm
    (fun i => by rw [F' _ rfl]; exact f1 i) (fun i => by rw [F' _ le]; exact f2 i)
  rw [J' _ rfl, J' _ le] at this
  linarith

end CSTR3.KB
