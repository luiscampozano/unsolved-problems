import CSTR.Field

namespace CSTR.KKCC_967

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem case_967_cmzm (k : Fin 6 → ℝ) (u d x y : Fin 3 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![1, 0, 0], ![2, 0, 0], ![1, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 1, 1]] : Fin 6 → Fin 3 → ℕ) ![![2, 0, 0], ![1, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 1, 1], ![2, 0, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![1, 0, 0], ![2, 0, 0], ![1, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 1, 1]] : Fin 6 → Fin 3 → ℕ) ![![2, 0, 0], ![1, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 1, 1], ![2, 0, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) (h2 : y 2 < x 2) : False := by
  have := hk 0; have := hx 0; have := hy 0; have := hx 1; have := hy 1; have := hx 2; have := hy 2
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 * x 2 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 1 * x 2 ^ 1 = 0 := by have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 * y 2 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 1 * y 2 ^ 1 = 0 := by have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 * x 2 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 * x 2 ^ 1 = 0 := by have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 * y 2 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 * y 2 ^ 1 = 0 := by have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex2 : u 2 - d 2 * x 2 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 * x 2 ^ 1 = 0 := by have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey2 : u 2 - d 2 * y 2 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 * y 2 ^ 1 = 0 := by have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  obtain ⟨z0, hz0, hzp0⟩ : ∃ z, y 0 = z * x 0 ∧ 0 < z := ⟨y 0 / x 0, by field_simp, div_pos (hy 0) (hx 0)⟩
  rw [hz0] at Ey0 Ey1 Ey2 h0
  have hs0 : 0 < -1 * (z0 - 1) := by have := lt_of_mul_lt_mul_right (show z0 * x 0 < 1 * x 0 by linarith) (le_of_lt (hx 0)); linarith
  rw [h1] at Ey0 Ey1 Ey2
  obtain ⟨z2, hz2, hzp2⟩ : ∃ z, y 2 = z * x 2 ∧ 0 < z := ⟨y 2 / x 2, by field_simp, div_pos (hy 2) (hx 2)⟩
  rw [hz2] at Ey0 Ey1 Ey2 h2
  have hs2 : 0 < -1 * (z2 - 1) := by have := lt_of_mul_lt_mul_right (show z2 * x 2 < 1 * x 2 by linarith) (le_of_lt (hx 2)); linarith
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1*x 2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1*x 2*z2 - 2*k 5*x 1*x 2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*x 2*z0 + 2*k 5*x 1*x 2*z2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < ((-k 0*x 0*z0 + k 0*x 0 + k 1*x 0^2*z0^2 - k 1*x 0^2 + 2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2 - 2*k 5*x 1*x 2*z2 + 2*k 5*x 1*x 2) : ℝ) := by have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linear_combination this + (1 : ℝ) * eN0
  have hU0 : 0 < ((k 1*x 0^2*z0^2 - k 1*x 0^2*z0 + 2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2*z0 + 2*k 5*x 1*x 2*z0 - 2*k 5*x 1*x 2*z2) : ℝ) := by have := mul_pos (hu 0) hs0; linear_combination this + (1 : ℝ) * eU0
  have zN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0 + k 3*x 0*x 1 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 1*x 2*z2 + k 5*x 1*x 2) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have eN2 : ((k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 1*x 2*z2 + k 5*x 1*x 2) : ℝ) = d 2 * x 2 * (z2 - 1) := by linear_combination Ey2 - Ex2
  have eU2 : ((k 4*x 0^2*z0^2 - k 4*x 0^2*z2) : ℝ) = u 2 * (z2 - 1) := by linear_combination Ey2 - z2 * Ex2
  have hN2 : 0 < ((-k 4*x 0^2*z0^2 + k 4*x 0^2 + k 5*x 1*x 2*z2 - k 5*x 1*x 2) : ℝ) := by have := mul_pos (mul_pos (hd 2) (hx 2)) hs2; linear_combination this + (1 : ℝ) * eN2
  have hU2 : 0 < ((-k 4*x 0^2*z0^2 + k 4*x 0^2*z2) : ℝ) := by have := mul_pos (hu 2) hs2; linear_combination this + (1 : ℝ) * eU2
  rcases lt_trichotomy ((-z0 + z2) : ℝ) 0 with hh0 | hh0 | hh0
  · have hhs0 : 0 < ((z0 - z2) : ℝ) := by linarith
    have t0 := (mul_pos hs0 hU0)
    have t1 := (mul_pos (mul_pos hhs0 hhs0) hU0)
    have t2 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs2) hU0)
    have t3 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs2) hU0)
    have t4 := (mul_pos (mul_pos (mul_pos hs0 hzp2) hhs0) hU0)
    have t5 := (mul_pos (mul_pos (mul_pos hs0 hs2) hs2) hU0)
    have t6 := (mul_pos (mul_pos (mul_pos hzp2 hzp2) hhs0) hU0)
    have t7 := (mul_pos (mul_pos (mul_pos hzp2 hs2) hs2) hU0)
    have t8 := (mul_pos hhs0 hN2)
    have t9 := (mul_pos (mul_pos hs0 hzp2) hU2)
    have t10 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs2) hU2)
    have t11 := (mul_pos (mul_pos (mul_pos hs0 hs0) hhs0) hU2)
    have t12 := (mul_pos (mul_pos (mul_pos hs0 hzp2) hs2) hU2)
    have t13 := (mul_pos (mul_pos (mul_pos hs0 hhs0) hhs0) hU2)
    have t14 := (mul_pos (mul_pos hs0 hhs0) hkp1)
    have t15 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hkp1)
    have t16 := (mul_pos (mul_pos (mul_pos hs0 hzp2) hs2) hkp1)
    have t17 := (mul_pos (mul_pos (mul_pos hs0 hhs0) hhs0) hkp1)
    have key : (0:ℝ) < 0 := by linear_combination (1/24 : ℝ) * t0 + (1/24 : ℝ) * t1 + (1/12 : ℝ) * t2 + (1/8 : ℝ) * t3 + (1/24 : ℝ) * t4 + (1/12 : ℝ) * t5 + (1/24 : ℝ) * t6 + (1/24 : ℝ) * t7 + (1/4 : ℝ) * t8 + (1/4 : ℝ) * t9 + (1/4 : ℝ) * t10 + (1/4 : ℝ) * t11 + (1/4 : ℝ) * t12 + (1/4 : ℝ) * t13 + (1/16 : ℝ) * t14 + (1/16 : ℝ) * t15 + (1/16 : ℝ) * t16 + (1/16 : ℝ) * t17
    exact absurd key (lt_irrefl 0)
  · have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
    have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
    have t3 := (mul_pos (mul_pos hzp0 hzp0) hN2)
    have t4 := (mul_pos (mul_pos hzp0 hs0) hN2)
    have t5 := (mul_pos (mul_pos hzp0 hs0) hU2)
    have t6 := (mul_pos (mul_pos hs0 hs0) hU2)
    have t7 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    have t8 := (mul_pos (mul_pos hzp0 hs0) hkp5)
    have q10 := mul_eq_zero_of_right ((k 5*x 1*x 2) : ℝ) hh0
    have q15 := mul_eq_zero_of_right ((k 4*x 0^2*z0^2 - 2*k 4*x 0^2*z0 + k 4*x 0^2) : ℝ) hh0
    have q16 := mul_eq_zero_of_right ((k 5*x 1*x 2*z0^2 - 2*k 5*x 1*x 2*z0 + k 5*x 1*x 2) : ℝ) hh0
    have q21 := mul_eq_zero_of_right ((-k 4*x 0^2*z0^2 + k 4*x 0^2*z0) : ℝ) hh0
    have q22 := mul_eq_zero_of_right ((-k 5*x 1*x 2*z0^2 + k 5*x 1*x 2*z0) : ℝ) hh0
    have key : (0:ℝ) < 0 := by linear_combination (1/8 : ℝ) * t0 + (1/4 : ℝ) * t1 + (1/8 : ℝ) * t2 + (1/8 : ℝ) * t3 + (1/8 : ℝ) * t4 + (1/8 : ℝ) * t5 + (1/8 : ℝ) * t6 + (1/8 : ℝ) * t7 + (1/8 : ℝ) * t8 + (-1/8 : ℝ) * q10 + (1/8 : ℝ) * q15 + (-1/8 : ℝ) * q16 + (1/8 : ℝ) * q21 + (-1/8 : ℝ) * q22
    exact absurd key (lt_irrefl 0)
  · have hhs0 : 0 < ((-z0 + z2) : ℝ) := by linarith
    have t0 := (mul_pos (mul_pos hzp0 hs2) hU0)
    have t1 := (mul_pos (mul_pos hs0 hs2) hU0)
    have t2 := (mul_pos (mul_pos hzp2 hzp2) hU0)
    have t3 := (mul_pos (mul_pos hs2 hhs0) hU0)
    have t4 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    have t5 := (mul_pos (mul_pos hzp0 hs2) hkp4)
    have t6 := (mul_pos (mul_pos hzp0 hhs0) hkp4)
    have t7 := (mul_pos hhs0 hkp5)
    have key : (0:ℝ) < 0 := by linear_combination (1/2 : ℝ) * t0 + (1/4 : ℝ) * t1 + (1/4 : ℝ) * t2 + (1/4 : ℝ) * t3 + (1/4 : ℝ) * t4 + (1/2 : ℝ) * t5 + (1/2 : ℝ) * t6 + (1/2 : ℝ) * t7
    exact absurd key (lt_irrefl 0)

end CSTR.KKCC_967
