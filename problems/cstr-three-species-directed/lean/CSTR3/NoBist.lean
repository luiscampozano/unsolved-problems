import CSTR3.Meaning
import Mathlib.Tactic.FinCases

/-!
# A criterion for not being bistable

The field is quadratic, so for two steady states `x, y` the matrix `J(x) + J(y)` kills `y - x` (`sum_jac_kill`).  If moreover
`J(y) - J(x)` has rank at most one (all products `aᵢ bⱼ`), then `det J(x) + det J(y) = 0`, while stability on three species needs
both determinants negative.  This happens whenever all the bimolecular reactants of the network are the same complex.
-/

namespace CSTR3

/-- A stable `3 × 3` real matrix has negative determinant. -/
lemma Stable.det_neg {J : Matrix (Fin 3) (Fin 3) ℝ} (h : Stable J) : J.det < 0 := by
  by_contra hd
  push Not at hd
  -- the characteristic polynomial takes a value `≤ 0` at `0` and is positive far away
  set f : ℝ → ℝ := fun t => (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - J).det with hf
  have e : ∀ t, f t = t ^ 3 - (J 0 0 + J 1 1 + J 2 2) * t ^ 2 +
      ((J 0 0 * J 1 1 - J 0 1 * J 1 0) + (J 0 0 * J 2 2 - J 0 2 * J 2 0) + (J 1 1 * J 2 2 - J 1 2 * J 2 1)) * t - J.det := by
    intro t
    simp only [hf, Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
      if_true, mul_one, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false, mul_zero, zero_sub]
    ring
  set p := J 0 0 + J 1 1 + J 2 2
  set q := (J 0 0 * J 1 1 - J 0 1 * J 1 0) + (J 0 0 * J 2 2 - J 0 2 * J 2 0) + (J 1 1 * J 2 2 - J 1 2 * J 2 1)
  set D := J.det
  have hT : 0 ≤ f (1 + |p| + |q| + |D|) := by
    rw [e]
    set T := 1 + |p| + |q| + |D| with hTd
    have a1 := abs_nonneg p; have a2 := abs_nonneg q; have a3 := abs_nonneg D
    have T1 : 1 ≤ T := by linarith
    have b1 : p * T ^ 2 ≤ |p| * T ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self p) (by positivity)
    have b2 : -(|q| * T ^ 2) ≤ q * T := by
      have : -(|q| * T) ≤ q * T := by nlinarith [neg_abs_le q]
      have : |q| * T ≤ |q| * T ^ 2 := by nlinarith [mul_nonneg a2 (by linarith : 0 ≤ T)]
      linarith
    have b3 : D ≤ |D| * T ^ 2 := by nlinarith [le_abs_self D, mul_nonneg a3 (by nlinarith : 0 ≤ T ^ 2 - 1)]
    have : T ^ 3 = T ^ 2 + |p| * T ^ 2 + |q| * T ^ 2 + |D| * T ^ 2 := by rw [hTd]; ring
    nlinarith [sq_nonneg T]
  have h0 : f 0 ≤ 0 := by rw [e]; simpa using hd
  have T0 : (0 : ℝ) ≤ 1 + |p| + |q| + |D| := by positivity
  have cf : ContinuousOn f (Set.Icc 0 (1 + |p| + |q| + |D|)) := by
    refine Continuous.continuousOn ?_
    have : f = fun t => t ^ 3 - p * t ^ 2 + q * t - D := funext e
    rw [this]; fun_prop
  obtain ⟨t, ht, h1⟩ := intermediate_value_Icc T0 cf ⟨h0, hT⟩
  have := h (t : ℂ) (by
    have e2 : ((t : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J.map fun x => (x : ℂ)).det = ((f t : ℝ) : ℂ) := by
      simp only [hf, Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
      push_cast [apply_ite]
      rfl
    rw [e2, h1]; simp)
  simp only [Complex.ofReal_re] at this
  exact absurd ht.1 (not_le.2 this)

/-- Monomials of degree at most two: the trapezoidal rule is exact. -/
lemma mono_trap {c : Cx} (hc : size c ≤ 2) (x y : Fin 3 → ℝ) :
    ∑ j, (dmono x c j + dmono y c j) * (y j - x j) = 2 * (mono y c - mono x c) := by
  obtain ⟨a, b, e⟩ := c
  simp only [size] at hc
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 2 := by omega
  have he : e ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases e <;>
    first
      | (exfalso; omega)
      | (simp [Fin.sum_univ_three, Fin.prod_univ_three, dmono, mono, co, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; done)
      | (simp [Fin.sum_univ_three, Fin.prod_univ_three, dmono, mono, co, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring)

/-- `(J(x) + J(y)) (y - x) = 2 (f(y) - f(x))`. -/
lemma sum_jac_kill {N : Finset Rx} (hN : ∀ r ∈ N, IsRx r) (k : Rx → ℝ) (u d x y : Fin 3 → ℝ) (i : Fin 3) :
    ∑ j, (jac N k d x i j + jac N k d y i j) * (y j - x j) = 2 * (field N k u d y i - field N k u d x i) := by
  have h1 : ∀ r ∈ N, ∑ j, (k r * (dmono x r.1 j * dl r i) + k r * (dmono y r.1 j * dl r i)) * (y j - x j) =
      k r * dl r i * (2 * (mono y r.1 - mono x r.1)) := fun r hr => by
    rw [← mono_trap (hN r hr).1, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∀ j, (jac N k d x i j + jac N k d y i j) * (y j - x j) = (if i = j then -2 * d i else 0) * (y j - x j) +
      ∑ r ∈ N, (k r * (dmono x r.1 j * dl r i) + k r * (dmono y r.1 j * dl r i)) * (y j - x j) := fun j => by
    rw [← Finset.sum_mul, Finset.sum_add_distrib, jac, jac]; split <;> ring
  rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_congr rfl h1]
  have h3 : ∑ j, (if i = j then -2 * d i else 0) * (y j - x j) = -2 * d i * (y i - x i) := by
    simp [ite_mul]
  have h4 : ∑ r ∈ N, k r * dl r i * (2 * (mono y r.1 - mono x r.1)) =
      2 * (∑ r ∈ N, k r * mono y r.1 * dl r i - ∑ r ∈ N, k r * mono x r.1 * dl r i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  rw [h3, h4]; simp only [field]; ring

/-- A `3 × 3` matrix that kills a nonzero vector has zero determinant. -/
lemma det_zero_of_kill {M : Matrix (Fin 3) (Fin 3) ℝ} {v : Fin 3 → ℝ} (hv : v ≠ 0) (h : ∀ i, ∑ j, M i j * v j = 0) : M.det = 0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [Fin.sum_univ_three] at h0 h1 h2
  have k0 : M.det * v 0 = 0 := by
    rw [Matrix.det_fin_three]
    linear_combination (M 1 1 * M 2 2 - M 1 2 * M 2 1) * h0 - (M 0 1 * M 2 2 - M 0 2 * M 2 1) * h1 + (M 0 1 * M 1 2 - M 0 2 * M 1 1) * h2
  have k1 : M.det * v 1 = 0 := by
    rw [Matrix.det_fin_three]
    linear_combination -(M 1 0 * M 2 2 - M 1 2 * M 2 0) * h0 + (M 0 0 * M 2 2 - M 0 2 * M 2 0) * h1 - (M 0 0 * M 1 2 - M 0 2 * M 1 0) * h2
  have k2 : M.det * v 2 = 0 := by
    rw [Matrix.det_fin_three]
    linear_combination (M 1 0 * M 2 1 - M 1 1 * M 2 0) * h0 - (M 0 0 * M 2 1 - M 0 1 * M 2 0) * h1 + (M 0 0 * M 1 1 - M 0 1 * M 1 0) * h2
  by_contra hd
  refine hv (funext fun i => ?_)
  fin_cases i
  · exact (mul_eq_zero.1 k0).resolve_left hd
  · exact (mul_eq_zero.1 k1).resolve_left hd
  · exact (mul_eq_zero.1 k2).resolve_left hd

/-- Two matrices whose sum is singular and whose difference has rank at most one have opposite determinants. -/
lemma det_add_zero {P Q : Matrix (Fin 3) (Fin 3) ℝ} {a b v : Fin 3 → ℝ} (hv : v ≠ 0) (h : ∀ i, ∑ j, (P i j + Q i j) * v j = 0)
    (hr : ∀ i j, Q i j - P i j = a i * b j) : P.det + Q.det = 0 := by
  have h0 : (P + Q).det = 0 := det_zero_of_kill hv h
  have hQ : ∀ i j, Q i j = P i j + a i * b j := fun i j => by linarith [hr i j]
  rw [Matrix.det_fin_three] at h0 ⊢
  rw [Matrix.det_fin_three]
  simp only [Matrix.add_apply, hQ] at h0 ⊢
  linear_combination h0 / 4

/-- If all the bimolecular reactants of a network are the same complex, two steady states have opposite Jacobian determinants. -/
theorem one_source {N : Finset Rx} (hN : ∀ r ∈ N, IsRx r) (c : Cx) (h : ∀ r ∈ N, size r.1 = 2 → r.1 = c) {k : Rx → ℝ}
    {u d x y : Fin 3 → ℝ} (hne : x ≠ y) (hx : ∀ i, field N k u d x i = 0) (hy : ∀ i, field N k u d y i = 0) :
    (jac N k d x).det + (jac N k d y).det = 0 := by
  have lin : ∀ e : Cx, size e ≤ 1 → ∀ j, dmono y e j = dmono x e j := by
    rintro ⟨a, b, e⟩ he j
    simp only [size] at he
    have ha : a ≤ 1 := by omega
    have hb : b ≤ 1 := by omega
    have hc : e ≤ 1 := by omega
    interval_cases a <;> interval_cases b <;> interval_cases e <;>
      first
        | (exfalso; omega)
        | (fin_cases j <;> simp [dmono])
  exact det_add_zero (P := jac N k d x) (Q := jac N k d y) (v := fun j => y j - x j)
    (a := fun i => ∑ r ∈ N, if r.1 = c then k r * dl r i else 0) (b := fun j => dmono y c j - dmono x c j)
    (fun h0 => hne (funext fun j => by have := congrFun h0 j; simp only [Pi.zero_apply] at this; linarith))
    (fun i => by rw [sum_jac_kill hN k u d x y i, hx, hy]; ring) (fun i j => by
      simp only [jac, add_sub_add_left_eq_sub]
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      by_cases hc : r.1 = c
      · rw [if_pos hc, hc]; ring
      · have : size r.1 ≤ 1 := by
          have h1 := (hN r hr).1
          have h2 : size r.1 ≠ 2 := fun h2 => hc (h r hr h2)
          omega
        rw [if_neg hc, lin r.1 this]; ring)

/-- **Criterion.**  If all the bimolecular reactants of a network are the same complex, the network is not bistable. -/
theorem not_bistable_of_one_source {N : Finset Rx} (hN : ∀ r ∈ N, IsRx r) (c : Cx)
    (h : ∀ r ∈ N, size r.1 = 2 → r.1 = c) : ¬ Bistable N := by
  rintro ⟨k, u, d, x, y, -, -, -, -, -, hne, hx, hy, sx, sy⟩
  have := one_source hN c h hne hx hy
  have h1 := sx.det_neg
  have h2 := sy.det_neg
  linarith

end CSTR3
