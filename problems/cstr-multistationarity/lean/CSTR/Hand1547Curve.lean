import CSTR.HandTop
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Network 1547 (A ⇌ 2B, 2A ⇌ B, A + B ⇌ 2C): reduction to one variable

`fA - fB` is a quadratic relation `3k₁B² + (d₁+3k₃)B = h(A)`, and `fC` is the quadratic
`2k₅C² + d₂C = u₂ + 2k₄AB`; both have exactly one positive root. Along that curve the steady states are the
zeros of `Ψ(A) = fA + fC/2`.
-/

namespace CSTR.Hand1547

set_option linter.unusedSimpArgs false

/-- The positive root of `a s² + b s = c`. -/
theorem root_eq (a b c s : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (h : a * s ^ 2 + b * s = c) :
    s = (-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a) := by
  have h1 : Real.sqrt (b ^ 2 + 4 * a * c) = 2 * a * s + b := by
    rw [show b ^ 2 + 4 * a * c = (2 * a * s + b) ^ 2 by rw [← h]; ring]
    exact Real.sqrt_sq (by positivity)
  rw [h1]; field_simp; ring

section
variable (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ)

noncomputable def hA (x : ℝ) : ℝ := 3 * k2 * x ^ 2 + (d0 + 3 * k0) * x + (u1 - u0)
noncomputable def D1 (x : ℝ) : ℝ := (d1 + 3 * k3) ^ 2 + 4 * (3 * k1) * hA k0 k2 d0 u0 u1 x
noncomputable def Yf (x : ℝ) : ℝ := (-(d1 + 3 * k3) + Real.sqrt (D1 k0 k1 k2 k3 d0 d1 u0 u1 x)) / (2 * (3 * k1))
noncomputable def D2 (x : ℝ) : ℝ := d2 ^ 2 + 4 * (2 * k5) * (u2 + 2 * k4 * x * Yf k0 k1 k2 k3 d0 d1 u0 u1 x)
noncomputable def Wf (x : ℝ) : ℝ := (-d2 + Real.sqrt (D2 k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x)) / (2 * (2 * k5))
noncomputable def Psi (x : ℝ) : ℝ :=
  u0 + u2 / 2 - (d0 + k0) * x + k1 * (Yf k0 k1 k2 k3 d0 d1 u0 u1 x) ^ 2 - 2 * k2 * x ^ 2
    + 2 * k3 * Yf k0 k1 k2 k3 d0 d1 u0 u1 x - d2 * Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x / 2
noncomputable def yp (x : ℝ) : ℝ := (6 * k2 * x + (d0 + 3 * k0)) / Real.sqrt (D1 k0 k1 k2 k3 d0 d1 u0 u1 x)
noncomputable def wp (x : ℝ) : ℝ :=
  2 * k4 * (Yf k0 k1 k2 k3 d0 d1 u0 u1 x + x * yp k0 k1 k2 k3 d0 d1 u0 u1 x) / Real.sqrt (D2 k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x)
noncomputable def Psid (x : ℝ) : ℝ :=
  -(d0 + k0) + 2 * k1 * Yf k0 k1 k2 k3 d0 d1 u0 u1 x * yp k0 k1 k2 k3 d0 d1 u0 u1 x - 4 * k2 * x
    + 2 * k3 * yp k0 k1 k2 k3 d0 d1 u0 u1 x - d2 / 2 * wp k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x
end

variable {k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ}

theorem hasDerivAt_Psi (hk1 : 0 < k1) (hk5 : 0 < k5) (x : ℝ) (h1 : 0 < D1 k0 k1 k2 k3 d0 d1 u0 u1 x)
    (h2 : 0 < D2 k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x) :
    HasDerivAt (Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) (Psid k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x) x := by
  have hD1 : HasDerivAt (D1 k0 k1 k2 k3 d0 d1 u0 u1) (4 * (3 * k1) * (6 * k2 * x + (d0 + 3 * k0))) x := by
    have h := ((((hasDerivAt_pow 2 x).const_mul (3 * k2)).add ((hasDerivAt_id' x).const_mul (d0 + 3 * k0))).add_const
      (u1 - u0)).const_mul (4 * (3 * k1)) |>.const_add ((d1 + 3 * k3) ^ 2)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [D1, hA, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]; try ring
    · push_cast; ring
  have hY : HasDerivAt (Yf k0 k1 k2 k3 d0 d1 u0 u1) (yp k0 k1 k2 k3 d0 d1 u0 u1 x) x := by
    have h := ((hD1.sqrt h1.ne').const_add (-(d1 + 3 * k3))).div_const (2 * (3 * k1))
    have hs : 0 < Real.sqrt (D1 k0 k1 k2 k3 d0 d1 u0 u1 x) := Real.sqrt_pos.2 h1
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [Yf]
    · simp only [yp]; field_simp; ring
  have hIn : HasDerivAt (fun s => u2 + 2 * k4 * s * Yf k0 k1 k2 k3 d0 d1 u0 u1 s)
      (2 * k4 * (Yf k0 k1 k2 k3 d0 d1 u0 u1 x + x * yp k0 k1 k2 k3 d0 d1 u0 u1 x)) x := by
    have h := (((hasDerivAt_id' x).const_mul (2 * k4)).mul hY).const_add u2
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]; try ring
    · ring
  have hD2 : HasDerivAt (D2 k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2)
      (4 * (2 * k5) * (2 * k4 * (Yf k0 k1 k2 k3 d0 d1 u0 u1 x + x * yp k0 k1 k2 k3 d0 d1 u0 u1 x))) x := by
    have h := (hIn.const_mul (4 * (2 * k5))).const_add (d2 ^ 2)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [D2])
  have hW : HasDerivAt (Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) (wp k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x) x := by
    have h := ((hD2.sqrt h2.ne').const_add (-d2)).div_const (2 * (2 * k5))
    have hs : 0 < Real.sqrt (D2 k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x) := Real.sqrt_pos.2 h2
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [Wf]
    · simp only [wp]; field_simp; ring
  have h := ((((((hasDerivAt_id' x).const_mul (d0 + k0)).const_sub (u0 + u2 / 2)).add (hY.pow 2 |>.const_mul k1)).sub
    ((hasDerivAt_pow 2 x).const_mul (2 * k2))).add (hY.const_mul (2 * k3))).sub (hW.const_mul d2 |>.div_const 2)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp only [Psi, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]; try ring
  · simp only [Psid]; push_cast; ring

end CSTR.Hand1547
