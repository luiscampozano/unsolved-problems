import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/-!
# `det(-J) > 0` at every positive steady state of network 1148

Split by the signs of the net flux `k₂A² − k₃BC` of `2A ⇌ B + C`, of `k₃W − P` (two blocks of the
determinant) and, in one case, of `2k₄B² − 2k₅C²`; each case has an exact certificate
`x·det(−J) = R + Σ λ·m·g` with `R` a polynomial with positive coefficients and `g ≥ 0`.
-/

namespace CSTR.Hand1148

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000


theorem det_pos (x y z : ℝ) (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2)
    (hA : -d0*x + k0*x - k1*x^2 - 2*k2*x^2 + 2*k3*y*z + u0 = 0) (hB : -d1*y + k2*x^2 - k3*y*z - 2*k4*y^2 + 2*k5*z^2 + u1 = 0) (hC : -d2*z + k2*x^2 - k3*y*z + 2*k4*y^2 - 2*k5*z^2 + u2 = 0) : 0 < d0*d1*d2 + d0*d1*k3*y + 4*d0*d1*k5*z + d0*d2*k3*z + 4*d0*d2*k4*y + 8*d0*k3*k4*y^2 + 8*d0*k3*k5*z^2 - d1*d2*k0 + 2*d1*d2*k1*x + 4*d1*d2*k2*x - d1*k0*k3*y - 4*d1*k0*k5*z + 2*d1*k1*k3*x*y + 8*d1*k1*k5*x*z + 16*d1*k2*k5*x*z - d2*k0*k3*z - 4*d2*k0*k4*y + 2*d2*k1*k3*x*z + 8*d2*k1*k4*x*y + 16*d2*k2*k4*x*y - 8*k0*k3*k4*y^2 - 8*k0*k3*k5*z^2 + 16*k1*k3*k4*x*y^2 + 16*k1*k3*k5*x*z^2 := by
  obtain ⟨g0, hg0⟩ : ∃ g : ℝ, g = d0*x - k0*x + k1*x^2 + 2*k2*x^2 - 2*k3*y*z := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g : ℝ, g = d1*y - k2*x^2 + k3*y*z + 2*k4*y^2 - 2*k5*z^2 := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g : ℝ, g = d2*z - k2*x^2 + k3*y*z - 2*k4*y^2 + 2*k5*z^2 := ⟨_, rfl⟩
  have e0 : g0 = u0 := by rw [hg0]; linear_combination -hA
  have p0 : 0 < g0 := by rw [e0]; exact hu0
  have e1 : g1 = u1 := by rw [hg1]; linear_combination -hB
  have p1 : 0 < g1 := by rw [e1]; exact hu1
  have e2 : g2 = u2 := by rw [hg2]; linear_combination -hC
  have p2 : 0 < g2 := by rw [e2]; exact hu2
  rcases le_total 0 (k2*x^2 - k3*y*z) with hJ | hJ <;> rcases le_total 0 (-d1*d2 + d1*k3*y - 4*d1*k5*z + d2*k3*z - 4*d2*k4*y + 8*k3*k4*y^2 + 8*k3*k5*z^2) with hW | hW
  · rcases le_total 0 (2*k4*y^2 - 2*k5*z^2) with ha | ha
    · obtain ⟨eJ, heJ⟩ : ∃ g : ℝ, g = k2*x^2 - k3*y*z := ⟨_, rfl⟩
      obtain ⟨eW, heW⟩ : ∃ g : ℝ, g = -d1*d2 + d1*k3*y - 4*d1*k5*z + d2*k3*z - 4*d2*k4*y + 8*k3*k4*y^2 + 8*k3*k5*z^2 := ⟨_, rfl⟩
      obtain ⟨ea, hea⟩ : ∃ g : ℝ, g = 2*k4*y^2 - 2*k5*z^2 := ⟨_, rfl⟩
      have qeJ : 0 ≤ eJ := by rw [heJ]; linarith
      have qeW : 0 ≤ eW := by rw [heW]; linarith
      have qea : 0 ≤ ea := by rw [hea]; linarith
      have key : x * (d0*d1*d2 + d0*d1*k3*y + 4*d0*d1*k5*z + d0*d2*k3*z + 4*d0*d2*k4*y + 8*d0*k3*k4*y^2 + 8*d0*k3*k5*z^2 - d1*d2*k0 + 2*d1*d2*k1*x + 4*d1*d2*k2*x - d1*k0*k3*y - 4*d1*k0*k5*z + 2*d1*k1*k3*x*y + 8*d1*k1*k5*x*z + 16*d1*k2*k5*x*z - d2*k0*k3*z - 4*d2*k0*k4*y + 2*d2*k1*k3*x*z + 8*d2*k1*k4*x*y + 16*d2*k2*k4*x*y - 8*k0*k3*k4*y^2 - 8*k0*k3*k5*z^2 + 16*k1*k3*k4*x*y^2 + 16*k1*k3*k5*x*z^2) = d1*d2*k1*x^2 + d1*k1*k3*x^2*y + 4*d1*k1*k5*x^2*z + d2*k1*k3*x^2*z + 4*d2*k1*k4*x^2*y + 8*k1*k3*k4*x^2*y^2 + 8*k1*k3*k5*x^2*z^2 + ((8) * (d2*k4*y) * g0 + (8) * (d1*k5*z) * g0 + (2) * (d1*d2) * g0 + (12) * (k3*k5*z^2) * g1 + (4) * (k3*k4*y^2) * g1 + (2) * (d2*k3*z) * g1 + (4) * (k3*k5*z^2) * g2 + (12) * (k3*k4*y^2) * g2 + (2) * (d1*k3*y) * g2 + (8) * (d2*k4*y) * eJ + (8) * (d1*k5*z) * eJ + (2) * (d1*d2) * eJ + (1) * (1) * (g0 * eW) + (4) * (k3) * (ea * ea)) := by
        subst hg0 hg1 hg2 heJ heW hea; ring
      have hR : 0 < d1*d2*k1*x^2 + d1*k1*k3*x^2*y + 4*d1*k1*k5*x^2*z + d2*k1*k3*x^2*z + 4*d2*k1*k4*x^2*y + 8*k1*k3*k4*x^2*y^2 + 8*k1*k3*k5*x^2*z^2 + ((8) * (d2*k4*y) * g0 + (8) * (d1*k5*z) * g0 + (2) * (d1*d2) * g0 + (12) * (k3*k5*z^2) * g1 + (4) * (k3*k4*y^2) * g1 + (2) * (d2*k3*z) * g1 + (4) * (k3*k5*z^2) * g2 + (12) * (k3*k4*y^2) * g2 + (2) * (d1*k3*y) * g2 + (8) * (d2*k4*y) * eJ + (8) * (d1*k5*z) * eJ + (2) * (d1*d2) * eJ + (1) * (1) * (g0 * eW) + (4) * (k3) * (ea * ea)) := by positivity
      rw [← key] at hR
      exact pos_of_mul_pos_right hR hx.le
    · obtain ⟨eJ, heJ⟩ : ∃ g : ℝ, g = k2*x^2 - k3*y*z := ⟨_, rfl⟩
      obtain ⟨eW, heW⟩ : ∃ g : ℝ, g = -d1*d2 + d1*k3*y - 4*d1*k5*z + d2*k3*z - 4*d2*k4*y + 8*k3*k4*y^2 + 8*k3*k5*z^2 := ⟨_, rfl⟩
      obtain ⟨ea, hea⟩ : ∃ g : ℝ, g = -2*k4*y^2 + 2*k5*z^2 := ⟨_, rfl⟩
      have qeJ : 0 ≤ eJ := by rw [heJ]; linarith
      have qeW : 0 ≤ eW := by rw [heW]; linarith
      have qea : 0 ≤ ea := by rw [hea]; linarith
      have key : x * (d0*d1*d2 + d0*d1*k3*y + 4*d0*d1*k5*z + d0*d2*k3*z + 4*d0*d2*k4*y + 8*d0*k3*k4*y^2 + 8*d0*k3*k5*z^2 - d1*d2*k0 + 2*d1*d2*k1*x + 4*d1*d2*k2*x - d1*k0*k3*y - 4*d1*k0*k5*z + 2*d1*k1*k3*x*y + 8*d1*k1*k5*x*z + 16*d1*k2*k5*x*z - d2*k0*k3*z - 4*d2*k0*k4*y + 2*d2*k1*k3*x*z + 8*d2*k1*k4*x*y + 16*d2*k2*k4*x*y - 8*k0*k3*k4*y^2 - 8*k0*k3*k5*z^2 + 16*k1*k3*k4*x*y^2 + 16*k1*k3*k5*x*z^2) = d1*d2*k1*x^2 + d1*k1*k3*x^2*y + 4*d1*k1*k5*x^2*z + d2*k1*k3*x^2*z + 4*d2*k1*k4*x^2*y + 8*k1*k3*k4*x^2*y^2 + 8*k1*k3*k5*x^2*z^2 + ((8) * (d2*k4*y) * g0 + (8) * (d1*k5*z) * g0 + (2) * (d1*d2) * g0 + (12) * (k3*k5*z^2) * g1 + (4) * (k3*k4*y^2) * g1 + (2) * (d2*k3*z) * g1 + (4) * (k3*k5*z^2) * g2 + (12) * (k3*k4*y^2) * g2 + (2) * (d1*k3*y) * g2 + (8) * (d2*k4*y) * eJ + (8) * (d1*k5*z) * eJ + (2) * (d1*d2) * eJ + (1) * (1) * (g0 * eW) + (4) * (k3) * (ea * ea)) := by
        subst hg0 hg1 hg2 heJ heW hea; ring
      have hR : 0 < d1*d2*k1*x^2 + d1*k1*k3*x^2*y + 4*d1*k1*k5*x^2*z + d2*k1*k3*x^2*z + 4*d2*k1*k4*x^2*y + 8*k1*k3*k4*x^2*y^2 + 8*k1*k3*k5*x^2*z^2 + ((8) * (d2*k4*y) * g0 + (8) * (d1*k5*z) * g0 + (2) * (d1*d2) * g0 + (12) * (k3*k5*z^2) * g1 + (4) * (k3*k4*y^2) * g1 + (2) * (d2*k3*z) * g1 + (4) * (k3*k5*z^2) * g2 + (12) * (k3*k4*y^2) * g2 + (2) * (d1*k3*y) * g2 + (8) * (d2*k4*y) * eJ + (8) * (d1*k5*z) * eJ + (2) * (d1*d2) * eJ + (1) * (1) * (g0 * eW) + (4) * (k3) * (ea * ea)) := by positivity
      rw [← key] at hR
      exact pos_of_mul_pos_right hR hx.le
  · obtain ⟨eJ, heJ⟩ : ∃ g : ℝ, g = k2*x^2 - k3*y*z := ⟨_, rfl⟩
    obtain ⟨eW, heW⟩ : ∃ g : ℝ, g = d1*d2 - d1*k3*y + 4*d1*k5*z - d2*k3*z + 4*d2*k4*y - 8*k3*k4*y^2 - 8*k3*k5*z^2 := ⟨_, rfl⟩
    have qeJ : 0 ≤ eJ := by rw [heJ]; linarith
    have qeW : 0 ≤ eW := by rw [heW]; linarith
    have key : x * (d0*d1*d2 + d0*d1*k3*y + 4*d0*d1*k5*z + d0*d2*k3*z + 4*d0*d2*k4*y + 8*d0*k3*k4*y^2 + 8*d0*k3*k5*z^2 - d1*d2*k0 + 2*d1*d2*k1*x + 4*d1*d2*k2*x - d1*k0*k3*y - 4*d1*k0*k5*z + 2*d1*k1*k3*x*y + 8*d1*k1*k5*x*z + 16*d1*k2*k5*x*z - d2*k0*k3*z - 4*d2*k0*k4*y + 2*d2*k1*k3*x*z + 8*d2*k1*k4*x*y + 16*d2*k2*k4*x*y - 8*k0*k3*k4*y^2 - 8*k0*k3*k5*z^2 + 16*k1*k3*k4*x*y^2 + 16*k1*k3*k5*x*z^2) = d1*d2*k1*x^2 + 4*d1*d2*k3*y*z + d1*k1*k3*x^2*y + 4*d1*k1*k5*x^2*z + 16*d1*k3*k5*y*z^2 + d2*k1*k3*x^2*z + 4*d2*k1*k4*x^2*y + 16*d2*k3*k4*y^2*z + 8*k1*k3*k4*x^2*y^2 + 8*k1*k3*k5*x^2*z^2 + ((8) * (k3*k5*z^2) * g0 + (8) * (k3*k4*y^2) * g0 + (4) * (d2*k4*y) * g0 + (1) * (d2*k3*z) * g0 + (4) * (d1*k5*z) * g0 + (1) * (d1*k3*y) * g0 + (1) * (d1*d2) * g0 + (2) * (1) * (eJ * eW)) := by
      subst hg0 hg1 hg2 heJ heW; ring
    have hR : 0 < d1*d2*k1*x^2 + 4*d1*d2*k3*y*z + d1*k1*k3*x^2*y + 4*d1*k1*k5*x^2*z + 16*d1*k3*k5*y*z^2 + d2*k1*k3*x^2*z + 4*d2*k1*k4*x^2*y + 16*d2*k3*k4*y^2*z + 8*k1*k3*k4*x^2*y^2 + 8*k1*k3*k5*x^2*z^2 + ((8) * (k3*k5*z^2) * g0 + (8) * (k3*k4*y^2) * g0 + (4) * (d2*k4*y) * g0 + (1) * (d2*k3*z) * g0 + (4) * (d1*k5*z) * g0 + (1) * (d1*k3*y) * g0 + (1) * (d1*d2) * g0 + (2) * (1) * (eJ * eW)) := by positivity
    rw [← key] at hR
    exact pos_of_mul_pos_right hR hx.le
  · obtain ⟨eJ, heJ⟩ : ∃ g : ℝ, g = -k2*x^2 + k3*y*z := ⟨_, rfl⟩
    obtain ⟨eW, heW⟩ : ∃ g : ℝ, g = -d1*d2 + d1*k3*y - 4*d1*k5*z + d2*k3*z - 4*d2*k4*y + 8*k3*k4*y^2 + 8*k3*k5*z^2 := ⟨_, rfl⟩
    have qeJ : 0 ≤ eJ := by rw [heJ]; linarith
    have qeW : 0 ≤ eW := by rw [heW]; linarith
    have key : x * (d0*d1*d2 + d0*d1*k3*y + 4*d0*d1*k5*z + d0*d2*k3*z + 4*d0*d2*k4*y + 8*d0*k3*k4*y^2 + 8*d0*k3*k5*z^2 - d1*d2*k0 + 2*d1*d2*k1*x + 4*d1*d2*k2*x - d1*k0*k3*y - 4*d1*k0*k5*z + 2*d1*k1*k3*x*y + 8*d1*k1*k5*x*z + 16*d1*k2*k5*x*z - d2*k0*k3*z - 4*d2*k0*k4*y + 2*d2*k1*k3*x*z + 8*d2*k1*k4*x*y + 16*d2*k2*k4*x*y - 8*k0*k3*k4*y^2 - 8*k0*k3*k5*z^2 + 16*k1*k3*k4*x*y^2 + 16*k1*k3*k5*x*z^2) = d1*d2*k1*x^2 + 4*d1*d2*k3*y*z + d1*k1*k3*x^2*y + 4*d1*k1*k5*x^2*z + 16*d1*k3*k5*y*z^2 + d2*k1*k3*x^2*z + 4*d2*k1*k4*x^2*y + 16*d2*k3*k4*y^2*z + 8*k1*k3*k4*x^2*y^2 + 8*k1*k3*k5*x^2*z^2 + ((8) * (d2*k4*y) * g0 + (8) * (d1*k5*z) * g0 + (2) * (d1*d2) * g0 + (1) * (1) * (g0 * eW) + (2) * (1) * (eJ * eW)) := by
      subst hg0 hg1 hg2 heJ heW; ring
    have hR : 0 < d1*d2*k1*x^2 + 4*d1*d2*k3*y*z + d1*k1*k3*x^2*y + 4*d1*k1*k5*x^2*z + 16*d1*k3*k5*y*z^2 + d2*k1*k3*x^2*z + 4*d2*k1*k4*x^2*y + 16*d2*k3*k4*y^2*z + 8*k1*k3*k4*x^2*y^2 + 8*k1*k3*k5*x^2*z^2 + ((8) * (d2*k4*y) * g0 + (8) * (d1*k5*z) * g0 + (2) * (d1*d2) * g0 + (1) * (1) * (g0 * eW) + (2) * (1) * (eJ * eW)) := by positivity
    rw [← key] at hR
    exact pos_of_mul_pos_right hR hx.le
  · obtain ⟨eJ, heJ⟩ : ∃ g : ℝ, g = -k2*x^2 + k3*y*z := ⟨_, rfl⟩
    obtain ⟨eW, heW⟩ : ∃ g : ℝ, g = d1*d2 - d1*k3*y + 4*d1*k5*z - d2*k3*z + 4*d2*k4*y - 8*k3*k4*y^2 - 8*k3*k5*z^2 := ⟨_, rfl⟩
    have qeJ : 0 ≤ eJ := by rw [heJ]; linarith
    have qeW : 0 ≤ eW := by rw [heW]; linarith
    have key : x * (d0*d1*d2 + d0*d1*k3*y + 4*d0*d1*k5*z + d0*d2*k3*z + 4*d0*d2*k4*y + 8*d0*k3*k4*y^2 + 8*d0*k3*k5*z^2 - d1*d2*k0 + 2*d1*d2*k1*x + 4*d1*d2*k2*x - d1*k0*k3*y - 4*d1*k0*k5*z + 2*d1*k1*k3*x*y + 8*d1*k1*k5*x*z + 16*d1*k2*k5*x*z - d2*k0*k3*z - 4*d2*k0*k4*y + 2*d2*k1*k3*x*z + 8*d2*k1*k4*x*y + 16*d2*k2*k4*x*y - 8*k0*k3*k4*y^2 - 8*k0*k3*k5*z^2 + 16*k1*k3*k4*x*y^2 + 16*k1*k3*k5*x*z^2) = d1*d2*k1*x^2 + 2*d1*d2*k3*y*z + d1*k1*k3*x^2*y + 4*d1*k1*k5*x^2*z + 2*d1*k3^2*y^2*z + 8*d1*k3*k5*y*z^2 + d2*k1*k3*x^2*z + 4*d2*k1*k4*x^2*y + 2*d2*k3^2*y*z^2 + 8*d2*k3*k4*y^2*z + 8*k1*k3*k4*x^2*y^2 + 8*k1*k3*k5*x^2*z^2 + 16*k3^2*k4*y^3*z + 16*k3^2*k5*y*z^3 + ((8) * (k3*k5*z^2) * g0 + (8) * (k3*k4*y^2) * g0 + (4) * (d2*k4*y) * g0 + (1) * (d2*k3*z) * g0 + (4) * (d1*k5*z) * g0 + (1) * (d1*k3*y) * g0 + (1) * (d1*d2) * g0 + (2) * (k2*x^2) * eW) := by
      subst hg0 hg1 hg2 heJ heW; ring
    have hR : 0 < d1*d2*k1*x^2 + 2*d1*d2*k3*y*z + d1*k1*k3*x^2*y + 4*d1*k1*k5*x^2*z + 2*d1*k3^2*y^2*z + 8*d1*k3*k5*y*z^2 + d2*k1*k3*x^2*z + 4*d2*k1*k4*x^2*y + 2*d2*k3^2*y*z^2 + 8*d2*k3*k4*y^2*z + 8*k1*k3*k4*x^2*y^2 + 8*k1*k3*k5*x^2*z^2 + 16*k3^2*k4*y^3*z + 16*k3^2*k5*y*z^3 + ((8) * (k3*k5*z^2) * g0 + (8) * (k3*k4*y^2) * g0 + (4) * (d2*k4*y) * g0 + (1) * (d2*k3*z) * g0 + (4) * (d1*k5*z) * g0 + (1) * (d1*k3*y) * g0 + (1) * (d1*d2) * g0 + (2) * (k2*x^2) * eW) := by positivity
    rw [← key] at hR
    exact pos_of_mul_pos_right hR hx.le

end CSTR.Hand1148
