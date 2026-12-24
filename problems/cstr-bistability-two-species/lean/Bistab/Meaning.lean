import Bistab.Inherit
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The definitions mean what they say

* `j11`, ..., `j22` are the partial derivatives of the two balances, in the sense of Mathlib (`HasDerivAt`);
* negative trace and positive determinant is the same as: every eigenvalue (complex root of `z² - tr z + det`) has negative
  real part.
-/

namespace Bistab

lemma mox_hasDerivAt (x y : ℝ) (a : ℕ × ℕ) : HasDerivAt (fun t => mo t y a) (mox x y a) x :=
  (hasDerivAt_pow a.1 x).mul_const (y ^ a.2)

lemma moy_hasDerivAt (x y : ℝ) (a : ℕ × ℕ) : HasDerivAt (fun t => mo x t a) (moy x y a) y :=
  (hasDerivAt_pow a.2 y).const_mul (x ^ a.1)

lemma tot_hasDerivAt (rx : List Rx) (k : Rx → ℝ) (γ : Rx → ℝ) (φ : ℝ → ℕ × ℕ → ℝ) (φ' : ℕ × ℕ → ℝ) (t : ℝ)
    (h : ∀ a, HasDerivAt (fun s => φ s a) (φ' a) t) : HasDerivAt (fun s => tot rx k (φ s) γ) (tot rx k φ' γ) t := by
  induction rx with
  | nil => simpa [tot] using hasDerivAt_const t (0 : ℝ)
  | cons e rx ih =>
    simp only [tot, List.map_cons, List.sum_cons] at ih ⊢
    exact (((h e.1).mul_const (γ e)).const_mul (k e)).add ih

/-- The Jacobian matrix is the matrix of partial derivatives. -/
theorem jacobian (rx : List Rx) (k : Rx → ℝ) (u1 u2 d1 d2 x y : ℝ) :
    HasDerivAt (fun t => f1 rx k u1 d1 t y) (j11 rx k d1 x y) x ∧ HasDerivAt (fun t => f1 rx k u1 d1 x t) (j12 rx k x y) y ∧
    HasDerivAt (fun t => f2 rx k u2 d2 t y) (j21 rx k x y) x ∧ HasDerivAt (fun t => f2 rx k u2 d2 x t) (j22 rx k d2 x y) y := by
  have l : ∀ u d t : ℝ, HasDerivAt (fun s => u - d * s) (-d) t := fun u d t => by
    simpa using ((hasDerivAt_id t).const_mul d).const_sub u
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (l u1 d1 x).add (tot_hasDerivAt rx k g1 (fun t => mo t y) _ x fun a => mox_hasDerivAt x y a)
  · exact (tot_hasDerivAt rx k g1 (fun t => mo x t) _ y fun a => moy_hasDerivAt x y a).const_add (u1 - d1 * x)
  · exact (tot_hasDerivAt rx k g2 (fun t => mo t y) _ x fun a => mox_hasDerivAt x y a).const_add (u2 - d2 * y)
  · exact (l u2 d2 y).add (tot_hasDerivAt rx k g2 (fun t => mo x t) _ y fun a => moy_hasDerivAt x y a)

/-- For a real `2 × 2` matrix with trace `T` and determinant `D`: both eigenvalues have negative real part ⇔ `T < 0 < D`. -/
theorem eigenvalues (T D : ℝ) : (∀ z : ℂ, z ^ 2 - T * z + D = 0 → z.re < 0) ↔ T < 0 ∧ 0 < D := by
  have parts : ∀ p q : ℝ, ((⟨p, q⟩ : ℂ) ^ 2 - T * ⟨p, q⟩ + D = 0) ↔ p ^ 2 - q ^ 2 - T * p + D = 0 ∧ 2 * p * q - T * q = 0 := by
    intro p q
    rw [Complex.ext_iff]
    simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.zero_im]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  constructor
  · intro h
    rcases le_or_gt 0 (T ^ 2 - 4 * D) with hs | hs
    · have hq := Real.sq_sqrt hs
      have h0 := Real.sqrt_nonneg (T ^ 2 - 4 * D)
      have r1 : (T + √(T ^ 2 - 4 * D)) / 2 < 0 := h ⟨(T + √(T ^ 2 - 4 * D)) / 2, 0⟩ ((parts _ _).2 ⟨by nlinarith, by ring⟩)
      have hT : T < 0 := by linarith
      refine ⟨hT, ?_⟩
      nlinarith
    · have hq := Real.sq_sqrt (by linarith : 0 ≤ 4 * D - T ^ 2)
      have r1 : T / 2 < 0 := h ⟨T / 2, √(4 * D - T ^ 2) / 2⟩ ((parts _ _).2 ⟨by nlinarith, by ring⟩)
      exact ⟨by linarith, by nlinarith [sq_nonneg T]⟩
  · rintro ⟨hT, hD⟩ ⟨p, q⟩ hz
    obtain ⟨h1, h2⟩ := (parts p q).1 hz
    show p < 0
    by_contra hp
    have hp := not_lt.1 hp
    rcases eq_or_ne q 0 with rfl | hq
    · nlinarith [mul_nonneg hp (neg_nonneg.2 hT.le), sq_nonneg p]
    · have : 2 * p - T = 0 := by
        have : (2 * p - T) * q = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hq
      linarith

/-- `Stable` in terms of the eigenvalues of the Jacobian matrix. -/
theorem stable_iff (rx : List Rx) (k : Rx → ℝ) (u1 u2 d1 d2 x y : ℝ) : Stable rx k u1 u2 d1 d2 x y ↔
    0 < x ∧ 0 < y ∧ f1 rx k u1 d1 x y = 0 ∧ f2 rx k u2 d2 x y = 0 ∧
      ∀ z : ℂ, z ^ 2 - (tr rx k d1 d2 x y : ℝ) * z + (de rx k d1 d2 x y : ℝ) = 0 → z.re < 0 := by
  rw [Stable, eigenvalues]

end Bistab
