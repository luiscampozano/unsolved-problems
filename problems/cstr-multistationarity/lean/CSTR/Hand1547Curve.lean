import CSTR.HandTop
import CSTR.Hand1547Det
import CSTR.Hand1547Id
import CSTR.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Network 1547 (A ⇌ 2B, 2A ⇌ B, A + B ⇌ 2C) by reduction to one variable

`fA − fB = 0` reads `3k₁B² + (d₁+3k₃)B = h(A)` with `h` increasing, and `fC = 0` reads
`2k₅C² + d₂C = u₂ + 2k₄AB`; B and C are the positive roots. The steady states are the zeros of
`Ψ(A) = fA + fC/2` with `h(A) > 0`. On the curve, `Ψ′·(6k₁B + d₁ + 3k₃)(4k₅C + d₂) = −det(−J) < 0`.
-/

namespace CSTR.Hand1547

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

/-- The positive root is positive and solves the equation. -/
theorem root_pos (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < (-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a) ∧
    a * ((-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a)) ^ 2 + b * ((-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a)) = c := by
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = Real.sqrt (b ^ 2 + 4 * a * c) := ⟨_, rfl⟩
  rw [← hSd]
  have hS2 : S ^ 2 = b ^ 2 + 4 * a * c := by rw [hSd]; exact Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := by rw [hSd]; exact Real.sqrt_nonneg _
  have hgt : b < S := by nlinarith
  refine ⟨div_pos (by linarith) (by positivity), ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (-b + S) / (2 * a) := ⟨_, rfl⟩
  rw [← hs]
  have hY : s * (2 * a) = -b + S := by rw [hs]; field_simp
  have h4 : 4 * a * (a * s ^ 2 + b * s - c) = 0 := by
    linear_combination (2 * a * s + b + S) * hY + hS2
  rcases mul_eq_zero.1 h4 with h | h
  · nlinarith
  · linarith

noncomputable def hA (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ := 3 * k2 * t ^ 2 + (d0 + 3 * k0) * t + (u1 - u0)
noncomputable def Yf (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ :=
  (-(d1 + 3 * k3) + Real.sqrt ((d1 + 3 * k3) ^ 2 + 4 * (3 * k1) * hA k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) / (2 * (3 * k1))
noncomputable def Wf (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ :=
  (-d2 + Real.sqrt (d2 ^ 2 + 4 * (2 * k5) * (u2 + 2 * k4 * t * Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t))) / (2 * (2 * k5))
noncomputable def Psi (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ :=
  u0 + u2 / 2 - (d0 + k0) * t + k1 * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ^ 2 - 2 * k2 * t ^ 2 + 2 * k3 * Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t - d2 * Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t / 2

theorem facts (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (t : ℝ) (ht : 0 < t) (hh : 0 < (hA k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) :
    0 < (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ∧ 0 < (Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ∧ 3 * k1 * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ^ 2 + (d1 + 3 * k3) * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) = (hA k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ∧
    2 * k5 * (Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ^ 2 + d2 * (Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) = u2 + 2 * k4 * t * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) := by
  obtain ⟨h1, h2⟩ := root_pos (3 * k1) (d1 + 3 * k3) (hA k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) (by positivity) (by positivity) hh
  have hY : (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) = (-(d1 + 3 * k3) + Real.sqrt ((d1 + 3 * k3) ^ 2 + 4 * (3 * k1) * (hA k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t))) / (2 * (3 * k1)) := rfl
  rw [← hY] at h1 h2
  obtain ⟨h3, h4⟩ := root_pos (2 * k5) d2 (u2 + 2 * k4 * t * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) (by positivity) hd2 (by positivity)
  have hW : (Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) = (-d2 + Real.sqrt (d2 ^ 2 + 4 * (2 * k5) * (u2 + 2 * k4 * t * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)))) / (2 * (2 * k5)) := rfl
  rw [← hW] at h3 h4
  exact ⟨h1, h3, by linear_combination h2, by linear_combination h4⟩

theorem hA_cont (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) : Continuous (hA k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) := by unfold hA; fun_prop

theorem deriv_facts (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (t : ℝ) (ht : 0 < t) (hh : 0 < (hA k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) : ∃ yd wd : ℝ,
    HasDerivAt (Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) (2*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1*yd - d0 - d2*wd/2 - k0 - 4*k2*t + 2*k3*yd) t ∧
    (6 * k1 * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + (d1 + 3 * k3)) * yd - (6 * k2 * t + (d0 + 3 * k0)) = 0 ∧
    (4 * k5 * (Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + d2) * wd - 2 * k4 * ((Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + t * yd) = 0 := by
  have dh : HasDerivAt (hA k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) (6 * k2 * t + (d0 + 3 * k0)) t := by
    have h := (((hasDerivAt_pow 2 t).const_mul (3 * k2)).add ((hasDerivAt_id' t).const_mul (d0 + 3 * k0))).add_const (u1 - u0)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [hA, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply]; try ring
    · push_cast; ring
  have hD1 : 0 < (d1 + 3 * k3) ^ 2 + 4 * (3 * k1) * (hA k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) := by positivity
  have dY0 := (((dh.const_mul (4 * (3 * k1))).const_add ((d1 + 3 * k3) ^ 2)).sqrt hD1.ne').const_add (-(d1 + 3 * k3)) |>.div_const (2 * (3 * k1))
  obtain ⟨yd, hyd⟩ : ∃ yd, HasDerivAt (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) yd t :=
    ⟨_, dY0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [Yf])⟩
  obtain ⟨hYp, -, -, -⟩ := facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht hh
  have hD2 : 0 < d2 ^ 2 + 4 * (2 * k5) * (u2 + 2 * k4 * t * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) := by positivity
  have dIn := (((hasDerivAt_id' t).const_mul (2 * k4)).mul hyd).const_add u2
  have dW0 := (((dIn.const_mul (4 * (2 * k5))).const_add (d2 ^ 2)).sqrt (by simpa [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply] using hD2.ne')).const_add (-d2) |>.div_const (2 * (2 * k5))
  obtain ⟨wd, hwd⟩ : ∃ wd, HasDerivAt (Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) wd t :=
    ⟨_, dW0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [Wf, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply]; try ring_nf)⟩
  -- a neighbourhood of t where the relations hold
  have hnb : ∀ᶠ s in nhds t, 0 < s ∧ 0 < hA k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s :=
    (eventually_gt_nhds ht).and ((hA_cont k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2).continuousAt.eventually (lt_mem_nhds hh))
  refine ⟨yd, wd, ?_, ?_, ?_⟩
  · have h := ((((((hasDerivAt_id' t).const_mul (d0 + k0)).const_sub (u0 + u2 / 2)).add ((hyd.pow 2).const_mul k1)).sub
      ((hasDerivAt_pow 2 t).const_mul (2 * k2))).add (hyd.const_mul (2 * k3))).sub ((hwd.const_mul d2).div_const 2)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [Psi, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply]; try ring
    · push_cast; ring
  · have hL0 := ((hyd.pow 2).const_mul (3 * k1)).add (hyd.const_mul (d1 + 3 * k3))
    have hL : HasDerivAt (fun s => 3 * k1 * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) ^ 2 + (d1 + 3 * k3) * Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) _ t :=
      hL0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply])
    have heq : (fun s => 3 * k1 * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) ^ 2 + (d1 + 3 * k3) * Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) =ᶠ[nhds t] hA k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 := by
      filter_upwards [hnb] with s hs
      exact (facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 s hs.1 hs.2).2.2.1
    have := (hL.congr_of_eventuallyEq heq.symm).unique dh
    norm_num at this; linear_combination this
  · have hL0 := ((hwd.pow 2).const_mul (2 * k5)).add (hwd.const_mul d2)
    have hL : HasDerivAt (fun s => 2 * k5 * (Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) ^ 2 + d2 * Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) _ t :=
      hL0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply])
    have hR : HasDerivAt (fun s => u2 + 2 * k4 * s * Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) _ t :=
      dIn.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply]; try ring)
    have heq : (fun s => 2 * k5 * (Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) ^ 2 + d2 * Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) =ᶠ[nhds t] (fun s => u2 + 2 * k4 * s * Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) := by
      filter_upwards [hnb] with s hs
      exact (facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 s hs.1 hs.2).2.2.2
    have := (hL.congr_of_eventuallyEq heq.symm).unique hR
    norm_num at this; linear_combination this

theorem slope_neg (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (t : ℝ) (ht : 0 < t) (hh : 0 < (hA k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) (hP : Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t = 0) :
    ∃ p, HasDerivAt (Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) p t ∧ p < 0 := by
  obtain ⟨hYp, hWp, hQ1, hQ2⟩ := facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht hh
  obtain ⟨yd, wd, hd, hyp, hwp⟩ := deriv_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht hh
  have hC : -d2*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 2*k4*t*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - 2*k5*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 + u2 = 0 := by linear_combination -hQ2
  have hA0 : -d0*t - k0*t + k1*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 - 2*k2*t^2 + 2*k3*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - k4*t*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + k5*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 + u0 = 0 := by
    have : Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t = 0 := hP
    unfold Psi at this; linear_combination this - hC / 2
  have hB : -d1*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 2*k0*t - 2*k1*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 + k2*t^2 - k3*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - k4*t*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + k5*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 + u1 = 0 := by
    simp only [hA] at hQ1; linear_combination hA0 - hQ1
  have hdet := det_pos t (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) (Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 ht hYp hWp hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 hA0 hB hC
  have key := slope_identity k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) (Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) yd wd (by linear_combination hyp) (by linear_combination hwp)
  have hM : 0 < 24*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1*k5 + 4*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d1*k5 + 12*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k3*k5 + 6*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2*k1 + d1*d2 + 3*d2*k3 := by positivity
  have hT : 48*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2*k1^2*k5*yd - 8*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d0*k1*k5 + 8*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d1*k1*k5*yd - 12*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2*k1*k5*wd - 24*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k0*k1*k5 - 48*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1*k2*k5*t + 72*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1*k3*k5*yd - 8*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d0*k3*k5 - 2*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d1*d2*k5*wd + 8*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d1*k3*k5*yd - 6*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2*k3*k5*wd - 24*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k0*k3*k5 - 48*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k2*k3*k5*t + 24*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k3^2*k5*yd + 12*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2*d2*k1^2*yd + 6*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2*d2*k1*k4 - 2*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d0*d2*k1 + 2*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d1*d2*k1*yd + (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d1*d2*k4 - 3*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2^2*k1*wd - 6*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2*k0*k1 - 12*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2*k1*k2*t + 18*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2*k1*k3*yd + 3*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2*k3*k4 - 2*d0*d2*k3 + d0*d2*k4*t - d1*d2^2*wd/2 + 2*d1*d2*k3*yd - 3*d2^2*k3*wd/2 - 6*d2*k0*k3 + 3*d2*k0*k4*t - 12*d2*k2*k3*t + 6*d2*k2*k4*t^2 + 6*d2*k3^2*yd = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · exact h
  refine ⟨_, hd, ?_⟩
  have hS : 0 < (6 * k1 * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + (d1 + 3 * k3)) * (4 * k5 * (Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + d2) := by positivity
  have hPS : (2*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1*yd - d0 - d2*wd/2 - k0 - 4*k2*t + 2*k3*yd) * ((6 * k1 * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + (d1 + 3 * k3)) * (4 * k5 * (Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + d2)) = -(d0*d1*d2 + 4*d0*d1*k5*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 4*d0*d2*k1*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + d0*d2*k3 + d0*d2*k4*t + 16*d0*k1*k5*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 4*d0*k3*k5*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + d1*d2*k0 + 4*d1*d2*k2*t + d1*d2*k4*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 4*d1*k0*k5*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 16*d1*k2*k5*t*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - 3*d2*k0*k3 + 3*d2*k0*k4*t + 12*d2*k1*k2*t*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 6*d2*k1*k4*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 + 6*d2*k2*k4*t^2 + 3*d2*k3*k4*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - 12*k0*k3*k5*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 48*k1*k2*k5*t*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) := by linear_combination hT
  by_contra hcon
  push Not at hcon
  have := mul_nonneg hcon hS.le
  linarith

end CSTR.Hand1547
