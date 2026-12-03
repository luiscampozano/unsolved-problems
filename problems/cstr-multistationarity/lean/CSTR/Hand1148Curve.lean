import CSTR.HandTop
import CSTR.Hand1148Det
import CSTR.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Network 1148 (A ⇌ 2A, 2A ⇌ B + C, 2B ⇌ 2C) by reduction to one variable, with B as the parameter

`fB − fC = 0` is `4k₅C² + d₂C = 4k₄B² + d₁B + u₂ − u₁` and `fB + fC = 0` is
`2k₂A² = d₁B + d₂C + 2k₃BC − u₁ − u₂`; C and A are the positive roots. The steady states are the zeros of
`Ψ(B) = fA(A(B), B, C(B))` on the interval where both right-hand sides are positive, and on the curve
`Ψ′·4k₂A(d₂ + 8k₅C) = −2·det(−J) < 0`.
-/

open Filter Topology

namespace CSTR.Hand1148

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
    a * ((-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a)) ^ 2 + b * ((-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a)) = c := by
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = Real.sqrt (b ^ 2 + 4 * a * c) := ⟨_, rfl⟩
  rw [← hSd]
  have hS2 : S ^ 2 = b ^ 2 + 4 * a * c := by rw [hSd]; exact Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := by rw [hSd]; exact Real.sqrt_nonneg _
  have hgt : b < S := by nlinarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (-b + S) / (2 * a) := ⟨_, rfl⟩
  rw [← hs]
  have hY : s * (2 * a) = -b + S := by rw [hs]; field_simp
  refine ⟨by rw [hs]; exact div_pos (by linarith) (by positivity), ?_⟩
  have h4 : 4 * a * (a * s ^ 2 + b * s - c) = 0 := by
    linear_combination (2 * a * s + b + S) * hY + hS2
  rcases mul_eq_zero.1 h4 with h | h
  · nlinarith
  · linarith

noncomputable def r (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ := 4 * k4 * t ^ 2 + d1 * t + (u2 - u1)
noncomputable def Zf (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ :=
  (-d2 + Real.sqrt (d2 ^ 2 + 4 * (4 * k5) * r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) / (2 * (4 * k5))
noncomputable def N (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ :=
  d1 * t + d2 * Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t + 2 * k3 * t * Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t - u1 - u2
noncomputable def Xf (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ := Real.sqrt (N k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t / (2 * k2))
noncomputable def Psi (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ := -d0*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + k0*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - k1*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 - 2*k2*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 + 2*k3*t*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + u0

theorem facts (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (t : ℝ) (ht : 0 < t) (hr : 0 < r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) (hN : 0 < N k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) :
    0 < (Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ∧ 0 < (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ∧ 4 * k5 * (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ^ 2 + d2 * (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) = r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t ∧ 2 * k2 * (Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ^ 2 = N k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t := by
  obtain ⟨h1, h2⟩ := root_pos (4 * k5) d2 (r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) (by positivity) hd2 hr
  have hZ : (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) = (-d2 + Real.sqrt (d2 ^ 2 + 4 * (4 * k5) * r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) / (2 * (4 * k5)) := rfl
  rw [← hZ] at h1 h2
  have hq : 0 < N k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t / (2 * k2) := by positivity
  refine ⟨Real.sqrt_pos.2 hq, h1, h2, ?_⟩
  unfold Xf; rw [Real.sq_sqrt hq.le]; field_simp

theorem cont_r (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) : Continuous (r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) := by unfold r; fun_prop
theorem cont_N (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) : Continuous (N k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) := by unfold N Zf r; fun_prop

theorem deriv_facts (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (t : ℝ) (ht : 0 < t) (hr : 0 < r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) (hN : 0 < N k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) : ∃ xd zd : ℝ,
    HasDerivAt (Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) (-d0*xd + k0*xd - 2*k1*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*xd - 4*k2*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*xd + 2*k3*t*zd + 2*k3*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) t ∧ -d1 - d2*zd + 4*k2*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*xd - 2*k3*t*zd - 2*k3*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) = 0 ∧ -d1 + d2*zd - 8*k4*t + 8*k5*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*zd = 0 := by
  obtain ⟨hX, hZp, -, -⟩ := facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht hr hN
  have dr : HasDerivAt (r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) (8 * k4 * t + d1) t := by
    have h := ((((hasDerivAt_pow 2 t).const_mul (4 * k4)).add ((hasDerivAt_id' t).const_mul d1)).add_const (u2 - u1))
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [r, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply]; try ring
    · push_cast; ring
  have hD : 0 < d2 ^ 2 + 4 * (4 * k5) * r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t := by positivity
  have dZ0 := (((dr.const_mul (4 * (4 * k5))).const_add (d2 ^ 2)).sqrt hD.ne').const_add (-d2) |>.div_const (2 * (4 * k5))
  obtain ⟨zd, hzd⟩ : ∃ zd, HasDerivAt (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) zd t :=
    ⟨_, dZ0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [Zf])⟩
  have dN : HasDerivAt (N k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) (d1 + d2 * zd + 2 * k3 * (t * zd + Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) t := by
    have h := (((((hasDerivAt_id' t).const_mul d1).add (hzd.const_mul d2)).add (((hasDerivAt_id' t).const_mul (2 * k3)).mul hzd)).sub_const u1).sub_const u2
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [N, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply]; try ring
    · ring
  have hq : 0 < N k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t / (2 * k2) := by positivity
  have dX0 := (dN.div_const (2 * k2)).sqrt hq.ne'
  obtain ⟨xd, hxd⟩ : ∃ xd, HasDerivAt (Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) xd t :=
    ⟨_, dX0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [Xf])⟩
  have hnb : ∀ᶠ s in 𝓝 t, 0 < s ∧ 0 < r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s ∧ 0 < N k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s :=
    (lt_mem_nhds ht).and (((cont_r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2).continuousAt.eventually (lt_mem_nhds hr)).and
      ((cont_N k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2).continuousAt.eventually (lt_mem_nhds hN)))
  refine ⟨xd, zd, ?_, ?_, ?_⟩
  · have h := (((((((((hxd.const_mul d0).neg.add (hxd.const_mul k0)).sub ((hxd.pow 2).const_mul k1)).sub
      ((hxd.pow 2).const_mul (2 * k2))).add ((((hasDerivAt_id' t).const_mul (2 * k3)).mul hzd))).add_const u0))))
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [Psi, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply]; ring
    · push_cast; ring
  · -- fB + fC = 0 along the curve: 2k₂X² = N
    have hL := (hxd.pow 2).const_mul (2 * k2)
    have heq : (fun s => 2 * k2 * (Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) ^ 2) =ᶠ[𝓝 t] N k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 := by
      filter_upwards [hnb] with s hs
      exact (facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 s hs.1 hs.2.1 hs.2.2).2.2.2
    have := (hL.congr_of_eventuallyEq heq.symm).unique dN
    norm_num at this; linear_combination this
  · -- fB − fC = 0 along the curve: 4k₅Z² + d₂Z = r
    have hL := ((hzd.pow 2).const_mul (4 * k5)).add (hzd.const_mul d2)
    have hL' : HasDerivAt (fun s => 4 * k5 * (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) ^ 2 + d2 * Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) _ t :=
      hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply])
    have heq : (fun s => 4 * k5 * (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) ^ 2 + d2 * Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) =ᶠ[𝓝 t] r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 := by
      filter_upwards [hnb] with s hs
      exact (facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 s hs.1 hs.2.1 hs.2.2).2.2.1
    have := (hL'.congr_of_eventuallyEq heq.symm).unique dr
    norm_num at this; linear_combination this

theorem slope_neg (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (t : ℝ) (ht : 0 < t) (hr : 0 < r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) (hN : 0 < N k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) (hP : Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t = 0) :
    ∃ p, HasDerivAt (Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) p t ∧ p < 0 := by
  obtain ⟨hX, hZ, hq1, hq2⟩ := facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht hr hN
  have hB : -d1*t + k2*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 - k3*t*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - 2*k4*t^2 + 2*k5*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 + u1 = 0 := by
    simp only [r, N] at hq1 hq2; linear_combination (hq2 + hq1) / 2
  have hC : -d2*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + k2*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 - k3*t*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 2*k4*t^2 - 2*k5*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 + u2 = 0 := by
    simp only [r, N] at hq1 hq2; linear_combination (hq2 - hq1) / 2
  have hA0 : -d0*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + k0*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - k1*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 - 2*k2*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 + 2*k3*t*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + u0 = 0 := hP
  have hdet := det_pos (Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) t (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hX ht hZ hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 hA0 hB hC
  obtain ⟨xd, zd, hd, e1, e2⟩ := deriv_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht hr hN
  refine ⟨_, hd, ?_⟩
  have hDp : 0 < 4*d2*k2*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 32*k2*k5*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) := by positivity
  have key : (-d0*xd + k0*xd - 2*k1*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*xd - 4*k2*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*xd + 2*k3*t*zd + 2*k3*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) * (4*d2*k2*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 32*k2*k5*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) = -2 * (d0*d1*d2 + d0*d1*k3*t + 4*d0*d1*k5*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + d0*d2*k3*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 4*d0*d2*k4*t + 8*d0*k3*k4*t^2 + 8*d0*k3*k5*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 - d1*d2*k0 + 2*d1*d2*k1*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 4*d1*d2*k2*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - d1*k0*k3*t - 4*d1*k0*k5*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 2*d1*k1*k3*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*t + 8*d1*k1*k5*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 16*d1*k2*k5*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - d2*k0*k3*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - 4*d2*k0*k4*t + 2*d2*k1*k3*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 8*d2*k1*k4*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*t + 16*d2*k2*k4*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*t - 8*k0*k3*k4*t^2 - 8*k0*k3*k5*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 + 16*k1*k3*k4*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*t^2 + 16*k1*k3*k5*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2) := by linear_combination (-d0*d2 - 8*d0*k5*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + d2*k0 - 2*d2*k1*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - 4*d2*k2*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 8*k0*k5*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - 16*k1*k5*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - 32*k2*k5*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) * e1 + (-d0*d2 - 2*d0*k3*t + d2*k0 - 2*d2*k1*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - 4*d2*k2*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 2*k0*k3*t - 4*k1*k3*(Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*t) * e2
  by_contra hcon
  push Not at hcon
  have := mul_nonneg hcon hDp.le
  linarith

end CSTR.Hand1148
