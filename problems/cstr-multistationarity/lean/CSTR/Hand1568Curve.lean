import CSTR.HandTop
import CSTR.HandImplicit
import CSTR.Hand1568Det
import CSTR.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Network 1568 (A ⇌ 2B, 2A ⇌ C, B ⇌ 2C) by reduction to one variable

`fC = 0` gives C as the positive root `Zc(A, B)` of a quadratic. Then `F(A, B) = fB(A, B, Zc(A, B))` is
strictly decreasing in B and has exactly one positive zero `B = Yr(A)` for every `A > 0`; `Yr` has no
closed form (it solves a quartic), and its derivative comes from the implicit function theorem
(`CSTR.implicit_hasDerivAt`). The steady states are the zeros of `Ψ(A) = fA(A, Yr A, Zc(A, Yr A))`, and on
the curve `Ψ′·D = −det(−J) < 0` with `D = ∂(fB, fC)/∂(B, C) > 0`.
-/

open Filter Topology

namespace CSTR.Hand1568

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem root_eq (a b c s : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (h : a * s ^ 2 + b * s = c) :
    s = (-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a) := by
  have h1 : Real.sqrt (b ^ 2 + 4 * a * c) = 2 * a * s + b := by
    rw [show b ^ 2 + 4 * a * c = (2 * a * s + b) ^ 2 by rw [← h]; ring]
    exact Real.sqrt_sq (by positivity)
  rw [h1]; field_simp; ring

theorem root_pos (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < (-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a) ∧
    a * ((-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a)) ^ 2 + b * ((-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a)) = c ∧
    Real.sqrt (b ^ 2 + 4 * a * c) = 2 * a * ((-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a)) + b := by
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = Real.sqrt (b ^ 2 + 4 * a * c) := ⟨_, rfl⟩
  rw [← hSd]
  have hS2 : S ^ 2 = b ^ 2 + 4 * a * c := by rw [hSd]; exact Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := by rw [hSd]; exact Real.sqrt_nonneg _
  have hgt : b < S := by nlinarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (-b + S) / (2 * a) := ⟨_, rfl⟩
  rw [← hs]
  have hY : s * (2 * a) = -b + S := by rw [hs]; field_simp
  refine ⟨by rw [hs]; exact div_pos (by linarith) (by positivity), ?_, by linarith⟩
  have h4 : 4 * a * (a * s ^ 2 + b * s - c) = 0 := by
    linear_combination (2 * a * s + b + S) * hY + hS2
  rcases mul_eq_zero.1 h4 with h | h
  · nlinarith
  · linarith

noncomputable def Zc (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y : ℝ) : ℝ :=
  (-(d2 + k3) + Real.sqrt ((d2 + k3) ^ 2 + 4 * (2 * k5) * (u2 + k2 * x ^ 2 + 2 * k4 * y))) / (2 * (2 * k5))
noncomputable def F (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y : ℝ) : ℝ :=
  u1 - (d1 + k4) * y + 2 * k0 * x - 2 * k1 * y ^ 2 + k5 * (Zc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y) ^ 2
noncomputable def Fx (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y : ℝ) : ℝ :=
  2 * k0 + 2 * k5 * Zc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y * (2 * k2 * x / Real.sqrt ((d2 + k3) ^ 2 + 4 * (2 * k5) * (u2 + k2 * x ^ 2 + 2 * k4 * y)))
noncomputable def Fy (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y : ℝ) : ℝ :=
  -(d1 + k4) - 4 * k1 * y + 2 * k5 * Zc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y * (2 * k4 / Real.sqrt ((d2 + k3) ^ 2 + 4 * (2 * k5) * (u2 + k2 * x ^ 2 + 2 * k4 * y)))
open Classical in
noncomputable def Yr (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x : ℝ) : ℝ :=
  if h : ∃ y, 0 < y ∧ F k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y = 0 then Classical.choose h else 1
noncomputable def Zf (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x : ℝ) : ℝ := Zc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x (Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x)
noncomputable def Psi (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x : ℝ) : ℝ := -d0*x - k0*x + k1*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x)^2 - 2*k2*x^2 + 2*k3*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x) + u0

/-- `Zc` is the positive root of `fC = 0`, and `√Dz = 4k₅·Zc + d₂ + k₃`. -/
theorem zc_facts (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (x y : ℝ) (hc : 0 < u2 + k2 * x ^ 2 + 2 * k4 * y) :
    0 < Zc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y ∧ 2 * k5 * (Zc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y) ^ 2 + (d2 + k3) * Zc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y = u2 + k2 * x ^ 2 + 2 * k4 * y ∧
    Real.sqrt ((d2 + k3) ^ 2 + 4 * (2 * k5) * (u2 + k2 * x ^ 2 + 2 * k4 * y)) = 4 * k5 * Zc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y + (d2 + k3) := by
  obtain ⟨h1, h2, h3⟩ := root_pos (2 * k5) (d2 + k3) (u2 + k2 * x ^ 2 + 2 * k4 * y) (by positivity) (by positivity) hc
  have e : Zc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y = (-(d2 + k3) + Real.sqrt ((d2 + k3) ^ 2 + 4 * (2 * k5) * (u2 + k2 * x ^ 2 + 2 * k4 * y))) / (2 * (2 * k5)) := rfl
  rw [← e] at h1 h2 h3
  exact ⟨h1, h2, by linear_combination h3⟩

/-- Two positive zeros of `F x ·` cannot satisfy `y₁ < y₂`. -/
theorem F_uniq_lt (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (x : ℝ) (hx : 0 < x) (y1 y2 : ℝ) (h1 : 0 < y1) (h2 : 0 < y2)
    (e1 : F k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y1 = 0) (e2 : F k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y2 = 0) (h : y1 < y2) : False := by
  obtain ⟨z1p, z1e, -⟩ := zc_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x y1 (by positivity)
  obtain ⟨z2p, z2e, -⟩ := zc_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x y2 (by positivity)
  unfold F at e1 e2
  obtain ⟨z1, hz1⟩ : ∃ z, z = Zc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y1 := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ z, z = Zc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y2 := ⟨_, rfl⟩
  rw [← hz1] at z1p z1e e1
  rw [← hz2] at z2p z2e e2
  have key : (z2 - z1) * (2 * k5 * (z1 + z2) + (d2 + k3)) = 2 * k4 * (y2 - y1) := by
    linear_combination z2e - z1e
  have hf : 0 < 2 * k5 * (z1 + z2) + (d2 + k3) := by positivity
  have hdz : 0 < z2 - z1 := by
    have : 0 < (z2 - z1) * (2 * k5 * (z1 + z2) + (d2 + k3)) := by rw [key]; nlinarith
    exact pos_of_mul_pos_left this hf.le
  have hdy : 0 < y2 - y1 := by linarith
  have hsum : d1 * (y2 - y1) + 2 * k1 * (y2 - y1) * (y2 + y1) + (d2 + k3) * (z2 - z1) / 2 = 0 := by
    linear_combination e1 - e2 + (z2e - z1e) / 2
  nlinarith [mul_pos hd1 hdy, mul_pos (mul_pos hk1 hdy) (add_pos h1 h2), mul_pos (add_pos hd2 hk3) hdz]

theorem F_uniq (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (x : ℝ) (hx : 0 < x) (y1 y2 : ℝ) (h1 : 0 < y1) (h2 : 0 < y2)
    (e1 : F k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y1 = 0) (e2 : F k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y2 = 0) : y1 = y2 := by
  rcases lt_trichotomy y1 y2 with h | h | h
  · exact (F_uniq_lt k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x hx y1 y2 h1 h2 e1 e2 h).elim
  · exact h
  · exact (F_uniq_lt k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x hx y2 y1 h2 h1 e2 e1 h).elim

theorem F_cont (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (x : ℝ) : Continuous (F k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x) := by
  unfold F Zc; fun_prop

/-- Every `x > 0` has a positive zero of `F x ·`. -/
theorem F_exists (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (x : ℝ) (hx : 0 < x) : ∃ y, 0 < y ∧ F k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y = 0 := by
  set Cx := u1 + 2 * k0 * x + u2 / 2 + k2 * x ^ 2 / 2 with hCx
  set M := Cx / (2 * k1) + 1 with hM
  have hCpos : 0 < Cx := by positivity
  have hMpos : 1 ≤ M := by have : 0 < Cx / (2 * k1) := by positivity
                           linarith
  have h0 : 0 < F k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x 0 := by
    unfold F; have := (zc_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x 0 (by positivity)).1; nlinarith [sq_nonneg (Zc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x 0)]
  have hMneg : F k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x M < 0 := by
    obtain ⟨zp, ze, -⟩ := zc_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x M (by positivity)
    unfold F
    have h2 : 2 * k1 * M ^ 2 > Cx := by
      have : 2 * k1 * M ≥ Cx + 2 * k1 := by rw [hM]; field_simp; ring_nf; linarith
      nlinarith
    nlinarith [mul_pos hk1 (show (0:ℝ) < M by linarith)]
  obtain ⟨y, hy, hFy⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ M by linarith) (F_cont k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x).continuousOn
    (show (0:ℝ) ∈ Set.Icc (F k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x M) (F k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x 0) from ⟨hMneg.le, h0.le⟩)
  refine ⟨y, lt_of_le_of_ne hy.1 ?_, hFy⟩
  rintro rfl; linarith

theorem Yr_facts (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (x : ℝ) (hx : 0 < x) : 0 < Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x ∧ F k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x (Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x) = 0 := by
  have h := F_exists k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x hx
  unfold Yr; rw [dif_pos h]; exact Classical.choose_spec h

theorem partials (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (x y : ℝ) (hc : 0 < u2 + k2 * x ^ 2 + 2 * k4 * y) :
    HasDerivAt (F k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 · y) (Fx k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y) x ∧ HasDerivAt (F k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x ·) (Fy k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y) y := by
  have hD : 0 < ((d2 + k3) ^ 2 + 4 * (2 * k5) * (u2 + k2 * x ^ 2 + 2 * k4 * y)) := by positivity
  have hs : 0 < Real.sqrt ((d2 + k3) ^ 2 + 4 * (2 * k5) * (u2 + k2 * x ^ 2 + 2 * k4 * y)) := Real.sqrt_pos.2 hD
  constructor
  · have hin := ((((hasDerivAt_pow 2 x).const_mul k2).const_add u2).add_const (2 * k4 * y)).const_mul (4 * (2 * k5))
      |>.const_add ((d2 + k3) ^ 2)
    have hz := ((hin.sqrt (by simpa [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply] using hD.ne')).const_add (-(d2 + k3))).div_const (2 * (2 * k5))
    have h := ((((hasDerivAt_id' x).const_mul (2 * k0)).const_add (u1 - (d1 + k4) * y)).sub_const (2 * k1 * y ^ 2)).add
      ((hz.pow 2).const_mul k5)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [F, Zc, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply]; try ring
    · simp only [Fx, Zc]; push_cast; field_simp; ring
  · have hin := ((((hasDerivAt_id' y).const_mul (2 * k4)).const_add (u2 + k2 * x ^ 2))).const_mul (4 * (2 * k5))
      |>.const_add ((d2 + k3) ^ 2)
    have hz := ((hin.sqrt (by simpa [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply] using hD.ne')).const_add (-(d2 + k3))).div_const (2 * (2 * k5))
    have h := (((((hasDerivAt_id' y).const_mul (d1 + k4)).const_sub (u1 + 2 * k0 * x)).sub
      ((hasDerivAt_pow 2 y).const_mul (2 * k1))).add ((hz.pow 2).const_mul k5))
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [F, Zc, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply]; ring
    · simp only [Fy, Zc]; push_cast; field_simp; ring

theorem Fy_neg (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (x y : ℝ) (hy : 0 < y) (hc : 0 < u2 + k2 * x ^ 2 + 2 * k4 * y) : Fy k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y < 0 := by
  obtain ⟨zp, -, hs⟩ := zc_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x y hc
  unfold Fy; rw [hs]
  have hS : 0 < 4 * k5 * Zc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y + (d2 + k3) := by positivity
  have : 2 * k5 * Zc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y * (2 * k4 / (4 * k5 * Zc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y + (d2 + k3))) < k4 := by
    rw [mul_div_assoc', div_lt_iff₀ hS]; nlinarith [mul_pos hk4 (add_pos hd2 hk3)]
  nlinarith

theorem Yr_deriv (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (t : ℝ) (ht : 0 < t) : ∃ yd, HasDerivAt (Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) yd t := by
  obtain ⟨hY, hF⟩ := Yr_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht
  have hnb : ∀ᶠ v : ℝ × ℝ in 𝓝 (t, Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t), 0 < v.1 ∧ 0 < v.2 :=
    ((continuous_fst.tendsto _).eventually (lt_mem_nhds ht)).and ((continuous_snd.tendsto _).eventually (lt_mem_nhds hY))
  have hcont : ∀ g : ℝ → ℝ → ℝ, (g = Fx k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 ∨ g = Fy k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) → ContinuousAt (Function.uncurry g) (t, Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) := by
    have hD : 0 < ((d2 + k3) ^ 2 + 4 * (2 * k5) * (u2 + k2 * t ^ 2 + 2 * k4 * (Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t))) := by positivity
    rintro g (rfl | rfl)
    · show ContinuousAt (fun p : ℝ × ℝ => Fx k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 p.1 p.2) _
      unfold Fx Zc; fun_prop (disch := exact (Real.sqrt_pos.2 hD).ne')
    · show ContinuousAt (fun p : ℝ × ℝ => Fy k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 p.1 p.2) _
      unfold Fy Zc; fun_prop (disch := exact (Real.sqrt_pos.2 hD).ne')
  refine ⟨_, implicit_hasDerivAt (F k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) (Fx k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) (Fy k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) (Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) t
    (hnb.mono fun v hv => (partials k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 v.1 v.2 (by have := hv.1; have := hv.2; positivity)).1)
    (hnb.mono fun v hv => (partials k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 v.1 v.2 (by have := hv.1; have := hv.2; positivity)).2)
    (hcont _ (Or.inl rfl)) (hcont _ (Or.inr rfl)) (Fy_neg k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t _ hY (by positivity)).ne hY ?_⟩
  filter_upwards [lt_mem_nhds ht] with x hx y hy hFxy
  rw [hF] at hFxy
  exact F_uniq k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x hx y _ hy (Yr_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x hx).1 hFxy (Yr_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x hx).2

theorem curve_eqs (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (s : ℝ) (hs : 0 < s) :
    -d1*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) + 2*k0*s - 2*k1*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s)^2 - k4*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) + k5*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s)^2 + u1 = 0 ∧ -d2*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) + k2*s^2 - k3*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) + 2*k4*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) - 2*k5*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s)^2 + u2 = 0 := by
  obtain ⟨hY, hF⟩ := Yr_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 s hs
  obtain ⟨-, hz, -⟩ := zc_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 s (Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) (by positivity)
  unfold F at hF
  exact ⟨by unfold Zf; linear_combination hF, by unfold Zf; linear_combination -hz⟩

theorem deriv_facts (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (t : ℝ) (ht : 0 < t) : ∃ yd zd : ℝ,
    HasDerivAt (Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) (-d0 - k0 + 2*k1*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*yd - 4*k2*t + 2*k3*zd) t ∧ -d1*yd + 2*k0 - 4*k1*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*yd - k4*yd + 2*k5*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*zd = 0 ∧ -d2*zd + 2*k2*t - k3*zd + 2*k4*yd - 4*k5*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*zd = 0 := by
  obtain ⟨yd, hyd⟩ := Yr_deriv k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht
  obtain ⟨hY, -⟩ := Yr_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht
  have hD : 0 < ((d2 + k3) ^ 2 + 4 * (2 * k5) * (u2 + k2 * t ^ 2 + 2 * k4 * (Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t))) := by positivity
  have hin := (((((hasDerivAt_pow 2 t).const_mul k2).const_add u2).add (hyd.const_mul (2 * k4)))).const_mul (4 * (2 * k5))
      |>.const_add ((d2 + k3) ^ 2)
  have hz0 := ((hin.sqrt (by simpa [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply] using hD.ne')).const_add (-(d2 + k3))).div_const (2 * (2 * k5))
  obtain ⟨zd, hzd⟩ : ∃ zd, HasDerivAt (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) zd t :=
    ⟨_, hz0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [Zf, Zc, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply])⟩
  have hnb : ∀ᶠ s in 𝓝 t, 0 < s := lt_mem_nhds ht
  refine ⟨yd, zd, ?_, ?_, ?_⟩
  · have h := ((((((hasDerivAt_id' t).const_mul (d0 + k0)).neg.add ((hyd.pow 2).const_mul k1)).sub
      ((hasDerivAt_pow 2 t).const_mul (2 * k2))).add (hzd.const_mul (2 * k3))).add_const u0)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [Psi, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply]; ring
    · push_cast; ring
  · have h := ((((((hyd.const_mul (d1 + k4)).neg.add ((hasDerivAt_id' t).const_mul (2 * k0))).sub
      ((hyd.pow 2).const_mul (2 * k1))).add ((hzd.pow 2).const_mul k5)).add_const u1))
    have h0 : (fun s => -((d1 + k4) * Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) + 2 * k0 * s - 2 * k1 * Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s ^ 2 + k5 * Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s ^ 2 + u1) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [hnb] with s hs
      have := (curve_eqs k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 s hs).1; linear_combination this
    have := (h.congr_of_eventuallyEq (by filter_upwards [h0] with s hs; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Function.comp] at hs ⊢; linarith)).unique (hasDerivAt_const t (0:ℝ))
    push_cast at this; linear_combination this
  · have h := ((((((hasDerivAt_pow 2 t).const_mul k2).add (hyd.const_mul (2 * k4))).sub (hzd.const_mul (d2 + k3))).sub
      ((hzd.pow 2).const_mul (2 * k5))).add_const u2)
    have h0 : (fun s => k2 * s ^ 2 + 2 * k4 * Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s - (d2 + k3) * Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s - 2 * k5 * Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s ^ 2 + u2) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [hnb] with s hs
      have := (curve_eqs k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 s hs).2; linear_combination this
    have := (h.congr_of_eventuallyEq (by filter_upwards [h0] with s hs; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply] at hs ⊢; linarith)).unique (hasDerivAt_const t (0:ℝ))
    push_cast at this; linear_combination this

theorem slope_neg (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (t : ℝ) (ht : 0 < t) (hP : Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t = 0) :
    ∃ p, HasDerivAt (Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) p t ∧ p < 0 := by
  obtain ⟨hY, -⟩ := Yr_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht
  obtain ⟨hZ, -, -⟩ := zc_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t (Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) (by positivity)
  have hZ' : 0 < (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) := hZ
  obtain ⟨hB, hC⟩ := curve_eqs k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht
  have hA0 : -d0*t - k0*t + k1*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 - 2*k2*t^2 + 2*k3*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + u0 = 0 := hP
  have hdet := det_pos t (Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 ht hY hZ' hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 hA0 hB hC
  obtain ⟨yd, zd, hd, h1, h2⟩ := deriv_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht
  refine ⟨_, hd, ?_⟩
  have hDp : 0 < d1*d2 + d1*k3 + 4*d1*k5*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 4*d2*k1*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + d2*k4 + 4*k1*k3*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 16*k1*k5*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + k3*k4 := by positivity
  have key : (-d0 - k0 + 2*k1*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*yd - 4*k2*t + 2*k3*zd) * (d1*d2 + d1*k3 + 4*d1*k5*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 4*d2*k1*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + d2*k4 + 4*k1*k3*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 16*k1*k5*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + k3*k4) = -(d0*d1*d2 + d0*d1*k3 + 4*d0*d1*k5*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 4*d0*d2*k1*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + d0*d2*k4 + 4*d0*k1*k3*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 16*d0*k1*k5*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + d0*k3*k4 + d1*d2*k0 + 4*d1*d2*k2*t + d1*k0*k3 + 4*d1*k0*k5*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 16*d1*k2*k5*t*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + d2*k0*k4 + 16*d2*k1*k2*t*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 4*d2*k2*k4*t - 7*k0*k3*k4 + 56*k1*k2*k5*t*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) := by linear_combination (-2*d2*k1*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - 2*k1*k3*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - 8*k1*k5*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - 4*k3*k4) * h1 + (-2*d1*k3 - 8*k1*k3*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - 4*k1*k5*(Yr k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - 2*k3*k4) * h2
  by_contra hcon
  push Not at hcon
  have := mul_nonneg hcon hDp.le
  linarith

end CSTR.Hand1568
