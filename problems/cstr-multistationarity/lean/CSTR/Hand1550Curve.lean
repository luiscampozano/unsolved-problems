import CSTR.HandTop
import CSTR.Hand1550Det
import CSTR.Hand1550Id
import CSTR.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Network 1550 (A ⇌ 2B, 2A ⇌ C, A + C ⇌ B) by reduction to one variable

`fC = 0` gives `C = (u₂ + k₂A² + k₅B)/(d₂ + k₃ + k₄A)`, and `(d₂+k₃+k₄A)·fB + k₄A·fC = 0` is a quadratic
`qa B² + qb B = qc` with `qa, qb, qc > 0`, so B is its positive root. The steady states are the zeros of
`Ψ(A) = fA(A, B(A), C(A))`. At each zero, `Ψ′·(2qa·B + qb) = -det(-J) < 0` (`slope_identity`, `det_pos`),
so `Ψ` crosses zero only once (`CSTR.one_crossing`).
-/

namespace CSTR.Hand1550

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false

theorem root_eq (a b c s : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (h : a * s ^ 2 + b * s = c) :
    s = (-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a) := by
  have h1 : Real.sqrt (b ^ 2 + 4 * a * c) = 2 * a * s + b := by
    rw [show b ^ 2 + 4 * a * c = (2 * a * s + b) ^ 2 by rw [← h]; ring]
    exact Real.sqrt_sq (by positivity)
  rw [h1]; field_simp; ring

noncomputable def qa (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ := 2*d2*k1 + 2*k1*k3 + 2*k1*k4*t
noncomputable def qb (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ := d1*d2 + d1*k3 + d1*k4*t + d2*k5 + k3*k5
noncomputable def qc (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ := 2*d2*k0*t + d2*u1 + 2*k0*k3*t + 2*k0*k4*t^2 + k2*k4*t^3 + k3*u1 + k4*u1*t + k4*u2*t
noncomputable def Yf (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ := (-qb k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t + Real.sqrt ((qb k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ^ 2 + 4 * qa k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t * qc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) / (2 * qa k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)
noncomputable def Zf (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ := (u2 + k2 * t ^ 2 + k5 * Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) / (d2 + k3 + k4*t)
noncomputable def Psi (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ := -d0*t - k0*t + k1*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 - 2*k2*t^2 + 2*k3*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - k4*t*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + k5*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + u0

theorem qa_pos (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (t : ℝ) (ht : 0 < t) : 0 < qa k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t := by unfold qa; positivity
theorem qb_pos (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (t : ℝ) (ht : 0 < t) : 0 < qb k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t := by unfold qb; positivity
theorem qc_pos (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (t : ℝ) (ht : 0 < t) : 0 < qc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t := by unfold qc; positivity

/-- Positivity of the curve and its two defining relations. -/
theorem facts (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (t : ℝ) (ht : 0 < t) :
    0 < (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ∧ 0 < (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ∧ (qa k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ^ 2 + (qb k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) = (qc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ∧ (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) * (d2 + k3 + k4*t) = u2 + k2 * t ^ 2 + k5 * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) := by
  have hqa := qa_pos k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht
  have hqb := qb_pos k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht
  have hqc := qc_pos k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht
  obtain ⟨Sq, hSq⟩ : ∃ Sq : ℝ, Sq = Real.sqrt ((qb k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ^ 2 + 4 * (qa k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) * (qc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) := ⟨_, rfl⟩
  have hS2 : Sq ^ 2 = (qb k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ^ 2 + 4 * (qa k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) * (qc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) := by rw [hSq]; exact Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ Sq := by rw [hSq]; exact Real.sqrt_nonneg _
  have hY : (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) * (2 * (qa k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) = -(qb k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + Sq := by
    unfold Yf; rw [← hSq]; field_simp
  have hgt : (qb k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) < Sq := by nlinarith
  have hYp : 0 < (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) := by
    have : 0 < (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) * (2 * (qa k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) := by rw [hY]; linarith
    exact pos_of_mul_pos_left this (by positivity)
  have hQ : (qa k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ^ 2 + (qb k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) = (qc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) := by
    have h4 : 4 * (qa k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) * ((qa k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ^ 2 + (qb k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - (qc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) = 0 := by
      linear_combination (2 * (qa k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + (qb k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + Sq) * hY + hS2
    rcases mul_eq_zero.1 h4 with h | h
    · linarith
    · linarith
  have hden : 0 < (d2 + k3 + k4*t) := by positivity
  refine ⟨hYp, ?_, hQ, ?_⟩
  · unfold Zf; positivity
  · unfold Zf; field_simp

/-- Derivative of `Ψ`, with the two implicit relations satisfied by the derivatives of B and C. -/
theorem deriv_facts (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (t : ℝ) (ht : 0 < t) : ∃ yd zd : ℝ,
    HasDerivAt (Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) (2*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1*yd - (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k4 - d0 - k0 - 4*k2*t + 2*k3*zd - k4*t*zd + k5*yd) t ∧
    (2 * (qa k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + (qb k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) * yd - ((2*d2*k0 + 2*k0*k3 + 4*k0*k4*t + 3*k2*k4*t^2 + k4*u1 + k4*u2) - (2*k1*k4) * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ^ 2 - (d1*k4) * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) = 0 ∧
    (d2 + k3 + k4*t) * zd - (2 * k2 * t + k5 * yd - k4 * (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) = 0 := by
  have hqa := qa_pos k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht
  have hqb := qb_pos k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht
  have hqc := qc_pos k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht
  have hden : 0 < (d2 + k3 + k4*t) := by positivity
  have dqa : HasDerivAt (qa k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) (2*k1*k4) t := by
    have h := ((hasDerivAt_id' t).const_mul (2*k1*k4)).const_add (2*d2*k1 + 2*k1*k3)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [qa]; try ring
    · try ring
  have dqb : HasDerivAt (qb k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) (d1*k4) t := by
    have h := ((hasDerivAt_id' t).const_mul (d1*k4)).const_add (d1*d2 + d1*k3 + d2*k5 + k3*k5)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [qb]; try ring
    · try ring
  have dqc : HasDerivAt (qc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) (2*d2*k0 + 2*k0*k3 + 4*k0*k4*t + 3*k2*k4*t^2 + k4*u1 + k4*u2) t := by
    have h := ((((hasDerivAt_pow 3 t).const_mul (k2*k4)).add ((hasDerivAt_pow 2 t).const_mul (2*k0*k4))).add
      ((hasDerivAt_id' t).const_mul (2*d2*k0 + 2*k0*k3 + k4*u1 + k4*u2))).const_add (d2*u1 + k3*u1)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [qc, Pi.add_apply]; ring
    · push_cast; ring
  have hD : 0 < (qb k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ^ 2 + 4 * (qa k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) * (qc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) := by positivity
  have dD := ((dqb.pow 2).add ((dqa.const_mul 4).mul dqc))
  have dY0 := ((dD.sqrt (by simpa using hD.ne')).add (dqb.neg)).div (dqa.const_mul 2) (by positivity)
  obtain ⟨yd, hyd⟩ : ∃ yd, HasDerivAt (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) yd t := by
    refine ⟨_, dY0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)⟩
    simp only [Yf, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply]; ring
  have dZ0 := ((((hasDerivAt_pow 2 t).const_mul k2).const_add u2).add (hyd.const_mul k5)).div
    (((hasDerivAt_id' t).const_mul k4).const_add (d2 + k3)) (by positivity)
  obtain ⟨zd, hzd⟩ : ∃ zd, HasDerivAt (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) zd t := by
    refine ⟨_, dZ0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)⟩
    simp only [Zf, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply]; try ring
  refine ⟨yd, zd, ?_, ?_, ?_⟩
  · have h := ((((((((hasDerivAt_id' t).const_mul d0).neg.sub ((hasDerivAt_id' t).const_mul k0)).add
      ((hyd.pow 2).const_mul k1)).sub ((hasDerivAt_pow 2 t).const_mul (2*k2))).add (hzd.const_mul (2*k3))).sub
      (((hasDerivAt_id' t).const_mul k4).mul hzd)).add (hyd.const_mul k5)).add_const u0
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [Psi, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply]; ring
    · push_cast; ring
  · -- differentiate qa·Y² + qb·Y = qc, valid near t
    have hL := (dqa.mul (hyd.pow 2)).add (dqb.mul hyd)
    have heq : (fun s => qa k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) ^ 2 + qb k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s * Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) =ᶠ[nhds t] qc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 s hs).2.2.1
    have := (hL.congr_of_eventuallyEq heq.symm).unique dqc
    norm_num at this; linear_combination this
  · have hL0 := hzd.mul (((hasDerivAt_id' t).const_mul k4).const_add (d2 + k3))
    have hL : HasDerivAt (fun s => Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s * (d2 + k3 + k4 * s)) _ t :=
      hL0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply]; try ring)
    have hR0 := (((hasDerivAt_pow 2 t).const_mul k2).const_add u2).add (hyd.const_mul k5)
    have hR : HasDerivAt (fun s => u2 + k2 * s ^ 2 + k5 * Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) _ t :=
      hR0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply])
    have heq : (fun s => Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s * (d2 + k3 + k4 * s)) =ᶠ[nhds t] (fun s => u2 + k2 * s ^ 2 + k5 * Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 s hs).2.2.2
    have := (hL.congr_of_eventuallyEq heq.symm).unique hR
    norm_num at this; linear_combination this

/-- At a zero of `Ψ`, the slope is negative. -/
theorem slope_neg (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (t : ℝ) (ht : 0 < t) (hP : Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t = 0) :
    ∃ p, HasDerivAt (Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) p t ∧ p < 0 := by
  obtain ⟨hYp, hZp, hQ, hZ⟩ := facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht
  obtain ⟨yd, zd, hd, hyp, hzp⟩ := deriv_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht
  have hqa := qa_pos k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht
  have hqb := qb_pos k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht
  have hden : 0 < (d2 + k3 + k4*t) := by positivity
  -- the point (t, B, C) is a steady state
  have hC : -d2*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + k2*t^2 - k3*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - k4*t*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + k5*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + u2 = 0 := by linear_combination -hZ
  have hB : -d1*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 2*k0*t - 2*k1*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 + k4*t*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - k5*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + u1 = 0 := by
    have h : (d2 + k3 + k4*t) * (-d1*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 2*k0*t - 2*k1*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 + k4*t*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - k5*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + u1) = 0 := by
      simp only [qa, qb, qc] at hQ
      linear_combination -hQ - k4 * t * hC
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact h
  have hA : -d0*t - k0*t + k1*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2 - 2*k2*t^2 + 2*k3*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - k4*t*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + k5*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + u0 = 0 := by simpa [Psi] using hP
  have hdet := det_pos t (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 ht hYp hZp hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 hA hB hC
  have key := slope_identity k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) yd zd (by simp only [qa, qb, qc] at hyp; linear_combination hyp) (by linear_combination hzp)
    (by linear_combination hZ) (by simp only [qa, qb, qc] at hQ; linear_combination hQ)
  have hM : 0 < 32*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2^6*k1^4 + 192*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2^5*k1^4*k3 + 192*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2^5*k1^4*k4*t + 480*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2^4*k1^4*k3^2 + 960*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2^4*k1^4*k3*k4*t + 480*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2^4*k1^4*k4^2*t^2 + 640*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2^3*k1^4*k3^3 + 1920*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2^3*k1^4*k3^2*k4*t + 1920*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2^3*k1^4*k3*k4^2*t^2 + 640*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2^3*k1^4*k4^3*t^3 + 480*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2^2*k1^4*k3^4 + 1920*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2^2*k1^4*k3^3*k4*t + 2880*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2^2*k1^4*k3^2*k4^2*t^2 + 1920*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2^2*k1^4*k3*k4^3*t^3 + 480*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2^2*k1^4*k4^4*t^4 + 192*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2*k1^4*k3^5 + 960*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2*k1^4*k3^4*k4*t + 1920*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2*k1^4*k3^3*k4^2*t^2 + 1920*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2*k1^4*k3^2*k4^3*t^3 + 960*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2*k1^4*k3*k4^4*t^4 + 192*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2*k1^4*k4^5*t^5 + 32*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1^4*k3^6 + 192*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1^4*k3^5*k4*t + 480*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1^4*k3^4*k4^2*t^2 + 640*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1^4*k3^3*k4^3*t^3 + 480*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1^4*k3^2*k4^4*t^4 + 192*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1^4*k3*k4^5*t^5 + 32*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1^4*k4^6*t^6 + 8*d1*d2^6*k1^3 + 48*d1*d2^5*k1^3*k3 + 48*d1*d2^5*k1^3*k4*t + 120*d1*d2^4*k1^3*k3^2 + 240*d1*d2^4*k1^3*k3*k4*t + 120*d1*d2^4*k1^3*k4^2*t^2 + 160*d1*d2^3*k1^3*k3^3 + 480*d1*d2^3*k1^3*k3^2*k4*t + 480*d1*d2^3*k1^3*k3*k4^2*t^2 + 160*d1*d2^3*k1^3*k4^3*t^3 + 120*d1*d2^2*k1^3*k3^4 + 480*d1*d2^2*k1^3*k3^3*k4*t + 720*d1*d2^2*k1^3*k3^2*k4^2*t^2 + 480*d1*d2^2*k1^3*k3*k4^3*t^3 + 120*d1*d2^2*k1^3*k4^4*t^4 + 48*d1*d2*k1^3*k3^5 + 240*d1*d2*k1^3*k3^4*k4*t + 480*d1*d2*k1^3*k3^3*k4^2*t^2 + 480*d1*d2*k1^3*k3^2*k4^3*t^3 + 240*d1*d2*k1^3*k3*k4^4*t^4 + 48*d1*d2*k1^3*k4^5*t^5 + 8*d1*k1^3*k3^6 + 48*d1*k1^3*k3^5*k4*t + 120*d1*k1^3*k3^4*k4^2*t^2 + 160*d1*k1^3*k3^3*k4^3*t^3 + 120*d1*k1^3*k3^2*k4^4*t^4 + 48*d1*k1^3*k3*k4^5*t^5 + 8*d1*k1^3*k4^6*t^6 + 8*d2^6*k1^3*k5 + 48*d2^5*k1^3*k3*k5 + 40*d2^5*k1^3*k4*k5*t + 120*d2^4*k1^3*k3^2*k5 + 200*d2^4*k1^3*k3*k4*k5*t + 80*d2^4*k1^3*k4^2*k5*t^2 + 160*d2^3*k1^3*k3^3*k5 + 400*d2^3*k1^3*k3^2*k4*k5*t + 320*d2^3*k1^3*k3*k4^2*k5*t^2 + 80*d2^3*k1^3*k4^3*k5*t^3 + 120*d2^2*k1^3*k3^4*k5 + 400*d2^2*k1^3*k3^3*k4*k5*t + 480*d2^2*k1^3*k3^2*k4^2*k5*t^2 + 240*d2^2*k1^3*k3*k4^3*k5*t^3 + 40*d2^2*k1^3*k4^4*k5*t^4 + 48*d2*k1^3*k3^5*k5 + 200*d2*k1^3*k3^4*k4*k5*t + 320*d2*k1^3*k3^3*k4^2*k5*t^2 + 240*d2*k1^3*k3^2*k4^3*k5*t^3 + 80*d2*k1^3*k3*k4^4*k5*t^4 + 8*d2*k1^3*k4^5*k5*t^5 + 8*k1^3*k3^6*k5 + 40*k1^3*k3^5*k4*k5*t + 80*k1^3*k3^4*k4^2*k5*t^2 + 80*k1^3*k3^3*k4^3*k5*t^3 + 40*k1^3*k3^2*k4^4*k5*t^4 + 8*k1^3*k3*k4^5*k5*t^5 := by positivity
  have hT : 8*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2*d2*k1^2*yd + 8*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2*k1^2*k3*yd + 8*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)^2*k1^2*k4*t*yd - 2*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2*k1*k4 + 6*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1*k3*k4 - 4*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1*k4^2*t + 2*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d1*d2*k1*yd + 2*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d1*k1*k3*yd + 2*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d1*k1*k4*t*yd - 4*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2*k0*k1 + 8*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2*k1*k3*zd - 4*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2*k1*k4*t*zd + 6*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2*k1*k5*yd - 4*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k0*k1*k3 - 4*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k0*k1*k4*t - 16*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1*k2*k3*t + 4*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1*k2*k4*t^2 + 8*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1*k3^2*zd + 4*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1*k3*k4*t*zd + 6*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1*k3*k5*yd - 4*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1*k4^2*t^2*zd + 4*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1*k4*k5*t*yd + 2*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d1*k3*k4 - (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d1*k4^2*t - (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*d2*k4*k5 - (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k3*k4*k5 + 2*d1*d2*k3*zd - d1*d2*k4*t*zd + d1*d2*k5*yd - 4*d1*k2*k3*t + 2*d1*k2*k4*t^2 + 2*d1*k3^2*zd + d1*k3*k4*t*zd + d1*k3*k5*yd - d1*k4^2*t^2*zd + d1*k4*k5*t*yd - 2*d2*k0*k5 + 2*d2*k3*k5*zd - d2*k4*k5*t*zd + d2*k5^2*yd - 6*k0*k3*k5 - 4*k2*k3*k5*t + 2*k3^2*k5*zd - k3*k4*k5*t*zd + k3*k5^2*yd = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · exact h
  refine ⟨_, hd, ?_⟩
  have hS : 0 < (2 * (2*d2*k1 + 2*k1*k3 + 2*k1*k4*t) * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + (d1*d2 + d1*k3 + d1*k4*t + d2*k5 + k3*k5)) := by positivity
  have hPS : (2*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k1*yd - (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*k4 - d0 - k0 - 4*k2*t + 2*k3*zd - k4*t*zd + k5*yd) * (2 * (2*d2*k1 + 2*k1*k3 + 2*k1*k4*t) * (Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + (d1*d2 + d1*k3 + d1*k4*t + d2*k5 + k3*k5)) = -(d0*d1*d2 + d0*d1*k3 + d0*d1*k4*t + 4*d0*d2*k1*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + d0*d2*k5 + 4*d0*k1*k3*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 4*d0*k1*k4*t*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + d0*k3*k5 + d1*d2*k0 + 4*d1*d2*k2*t + d1*d2*k4*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + d1*k0*k3 + d1*k0*k4*t + 6*d1*k2*k4*t^2 + 3*d1*k3*k4*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) - d2*k0*k5 + 16*d2*k1*k2*t*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 2*d2*k1*k4*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 4*d2*k2*k5*t - 5*k0*k3*k5 + 20*k1*k2*k4*t^2*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) + 10*k1*k3*k4*(Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)*(Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t)) := by linear_combination hT
  by_contra hcon
  push Not at hcon
  have := mul_nonneg hcon hS.le
  linarith

end CSTR.Hand1550
