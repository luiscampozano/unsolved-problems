import CSTR.Field

namespace CSTR.KKGQ_342

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem case_342_cmpmmp (k : Fin 4 → ℝ) (u d x y : Fin 5 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0], ![0, 1, 1, 0, 0], ![1, 0, 0, 1, 0], ![0, 1, 0, 0, 1]] : Fin 4 → Fin 5 → ℕ) ![![0, 1, 1, 0, 0], ![2, 0, 0, 0, 0], ![0, 1, 0, 0, 1], ![1, 0, 0, 1, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0], ![0, 1, 1, 0, 0], ![1, 0, 0, 1, 0], ![0, 1, 0, 0, 1]] : Fin 4 → Fin 5 → ℕ) ![![0, 1, 1, 0, 0], ![2, 0, 0, 0, 0], ![0, 1, 0, 0, 1], ![1, 0, 0, 1, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) (h2 : y 2 < x 2) (h3 : y 3 < x 3) (h4 : x 4 < y 4) : False := by
  have := hk 0; have := hx 0; have := hy 0; have := hx 1; have := hy 1; have := hx 2; have := hy 2; have := hx 3; have := hy 3; have := hx 4; have := hy 4
  have Ex0 : u 0 - d 0 * x 0 + (-2) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 + (2) * k 1 * x 0 ^ 0 * x 1 ^ 1 * x 2 ^ 1 * x 3 ^ 0 * x 4 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 1 * x 4 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 = 0 := by have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey0 : u 0 - d 0 * y 0 + (-2) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 + (2) * k 1 * y 0 ^ 0 * y 1 ^ 1 * y 2 ^ 1 * y 3 ^ 0 * y 4 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 1 * y 4 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 = 0 := by have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 + (-1) * k 1 * x 0 ^ 0 * x 1 ^ 1 * x 2 ^ 1 * x 3 ^ 0 * x 4 ^ 0 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 1 * x 4 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 = 0 := by have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 + (-1) * k 1 * y 0 ^ 0 * y 1 ^ 1 * y 2 ^ 1 * y 3 ^ 0 * y 4 ^ 0 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 1 * y 4 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 = 0 := by have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex2 : u 2 - d 2 * x 2 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 + (-1) * k 1 * x 0 ^ 0 * x 1 ^ 1 * x 2 ^ 1 * x 3 ^ 0 * x 4 ^ 0 = 0 := by have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey2 : u 2 - d 2 * y 2 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 + (-1) * k 1 * y 0 ^ 0 * y 1 ^ 1 * y 2 ^ 1 * y 3 ^ 0 * y 4 ^ 0 = 0 := by have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex3 : u 3 - d 3 * x 3 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 1 * x 4 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 = 0 := by have h := hfx 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey3 : u 3 - d 3 * y 3 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 1 * y 4 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 = 0 := by have h := hfy 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex4 : u 4 - d 4 * x 4 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 1 * x 4 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 = 0 := by have h := hfx 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey4 : u 4 - d 4 * y 4 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 1 * y 4 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 = 0 := by have h := hfy 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  obtain ⟨z0, hz0, hzp0⟩ : ∃ z, y 0 = z * x 0 ∧ 0 < z := ⟨y 0 / x 0, by field_simp, div_pos (hy 0) (hx 0)⟩
  rw [hz0] at Ey0 Ey1 Ey2 Ey3 Ey4 h0
  have hs0 : 0 < -1 * (z0 - 1) := by have := lt_of_mul_lt_mul_right (show z0 * x 0 < 1 * x 0 by linarith) (le_of_lt (hx 0)); linarith
  obtain ⟨z1, hz1, hzp1⟩ : ∃ z, y 1 = z * x 1 ∧ 0 < z := ⟨y 1 / x 1, by field_simp, div_pos (hy 1) (hx 1)⟩
  rw [hz1] at Ey0 Ey1 Ey2 Ey3 Ey4 h1
  have hs1 : 0 < 1 * (z1 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 1 < z1 * x 1 by linarith) (le_of_lt (hx 1)); linarith
  obtain ⟨z2, hz2, hzp2⟩ : ∃ z, y 2 = z * x 2 ∧ 0 < z := ⟨y 2 / x 2, by field_simp, div_pos (hy 2) (hx 2)⟩
  rw [hz2] at Ey0 Ey1 Ey2 h2
  have hs2 : 0 < -1 * (z2 - 1) := by have := lt_of_mul_lt_mul_right (show z2 * x 2 < 1 * x 2 by linarith) (le_of_lt (hx 2)); linarith
  obtain ⟨z3, hz3, hzp3⟩ : ∃ z, y 3 = z * x 3 ∧ 0 < z := ⟨y 3 / x 3, by field_simp, div_pos (hy 3) (hx 3)⟩
  rw [hz3] at Ey0 Ey1 Ey3 Ey4 h3
  have hs3 : 0 < -1 * (z3 - 1) := by have := lt_of_mul_lt_mul_right (show z3 * x 3 < 1 * x 3 by linarith) (le_of_lt (hx 3)); linarith
  obtain ⟨z4, hz4, hzp4⟩ : ∃ z, y 4 = z * x 4 ∧ 0 < z := ⟨y 4 / x 4, by field_simp, div_pos (hy 4) (hx 4)⟩
  rw [hz4] at Ey0 Ey1 Ey3 Ey4 h4
  have hs4 : 0 < 1 * (z4 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 4 < z4 * x 4 by linarith) (le_of_lt (hx 4)); linarith
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 1*x 2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0*x 3) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1*x 4) : ℝ) := by have := hk 3; positivity
  have eN0 : ((-2*k 0*x 0^2*z0^2 + 2*k 0*x 0^2 + 2*k 1*x 1*x 2*z1*z2 - 2*k 1*x 1*x 2 - k 2*x 0*x 3*z0*z3 + k 2*x 0*x 3 + k 3*x 1*x 4*z1*z4 - k 3*x 1*x 4) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*x 0^2*z0^2 + 2*k 0*x 0^2*z0 - 2*k 1*x 1*x 2*z0 + 2*k 1*x 1*x 2*z1*z2 - k 2*x 0*x 3*z0*z3 + k 2*x 0*x 3*z0 - k 3*x 1*x 4*z0 + k 3*x 1*x 4*z1*z4) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < ((2*k 0*x 0^2*z0^2 - 2*k 0*x 0^2 - 2*k 1*x 1*x 2*z1*z2 + 2*k 1*x 1*x 2 + k 2*x 0*x 3*z0*z3 - k 2*x 0*x 3 - k 3*x 1*x 4*z1*z4 + k 3*x 1*x 4) : ℝ) := by have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linear_combination this + (1 : ℝ) * eN0
  have hU0 : 0 < ((2*k 0*x 0^2*z0^2 - 2*k 0*x 0^2*z0 + 2*k 1*x 1*x 2*z0 - 2*k 1*x 1*x 2*z1*z2 + k 2*x 0*x 3*z0*z3 - k 2*x 0*x 3*z0 + k 3*x 1*x 4*z0 - k 3*x 1*x 4*z1*z4) : ℝ) := by have := mul_pos (hu 0) hs0; linear_combination this + (1 : ℝ) * eU0
  have eN1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 1*x 2*z1*z2 + k 1*x 1*x 2 + k 2*x 0*x 3*z0*z3 - k 2*x 0*x 3 - k 3*x 1*x 4*z1*z4 + k 3*x 1*x 4) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2*z1 - k 1*x 1*x 2*z1*z2 + k 1*x 1*x 2*z1 + k 2*x 0*x 3*z0*z3 - k 2*x 0*x 3*z1 - k 3*x 1*x 4*z1*z4 + k 3*x 1*x 4*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 1*x 2*z1*z2 + k 1*x 1*x 2 + k 2*x 0*x 3*z0*z3 - k 2*x 0*x 3 - k 3*x 1*x 4*z1*z4 + k 3*x 1*x 4) : ℝ) := by have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linear_combination this + (-1 : ℝ) * eN1
  have hU1 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2*z1 - k 1*x 1*x 2*z1*z2 + k 1*x 1*x 2*z1 + k 2*x 0*x 3*z0*z3 - k 2*x 0*x 3*z1 - k 3*x 1*x 4*z1*z4 + k 3*x 1*x 4*z1) : ℝ) := by have := mul_pos (hu 1) hs1; linear_combination this + (-1 : ℝ) * eU1
  have eN2 : ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 1*x 2*z1*z2 + k 1*x 1*x 2) : ℝ) = d 2 * x 2 * (z2 - 1) := by linear_combination Ey2 - Ex2
  have eU2 : ((k 0*x 0^2*z0^2 - k 0*x 0^2*z2 - k 1*x 1*x 2*z1*z2 + k 1*x 1*x 2*z2) : ℝ) = u 2 * (z2 - 1) := by linear_combination Ey2 - z2 * Ex2
  have hN2 : 0 < ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 1*x 2*z1*z2 - k 1*x 1*x 2) : ℝ) := by have := mul_pos (mul_pos (hd 2) (hx 2)) hs2; linear_combination this + (1 : ℝ) * eN2
  have hU2 : 0 < ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z2 + k 1*x 1*x 2*z1*z2 - k 1*x 1*x 2*z2) : ℝ) := by have := mul_pos (hu 2) hs2; linear_combination this + (1 : ℝ) * eU2
  have eN3 : ((-k 2*x 0*x 3*z0*z3 + k 2*x 0*x 3 + k 3*x 1*x 4*z1*z4 - k 3*x 1*x 4) : ℝ) = d 3 * x 3 * (z3 - 1) := by linear_combination Ey3 - Ex3
  have eU3 : ((-k 2*x 0*x 3*z0*z3 + k 2*x 0*x 3*z3 + k 3*x 1*x 4*z1*z4 - k 3*x 1*x 4*z3) : ℝ) = u 3 * (z3 - 1) := by linear_combination Ey3 - z3 * Ex3
  have hN3 : 0 < ((k 2*x 0*x 3*z0*z3 - k 2*x 0*x 3 - k 3*x 1*x 4*z1*z4 + k 3*x 1*x 4) : ℝ) := by have := mul_pos (mul_pos (hd 3) (hx 3)) hs3; linear_combination this + (1 : ℝ) * eN3
  have hU3 : 0 < ((k 2*x 0*x 3*z0*z3 - k 2*x 0*x 3*z3 - k 3*x 1*x 4*z1*z4 + k 3*x 1*x 4*z3) : ℝ) := by have := mul_pos (hu 3) hs3; linear_combination this + (1 : ℝ) * eU3
  have eN4 : ((k 2*x 0*x 3*z0*z3 - k 2*x 0*x 3 - k 3*x 1*x 4*z1*z4 + k 3*x 1*x 4) : ℝ) = d 4 * x 4 * (z4 - 1) := by linear_combination Ey4 - Ex4
  have eU4 : ((k 2*x 0*x 3*z0*z3 - k 2*x 0*x 3*z4 - k 3*x 1*x 4*z1*z4 + k 3*x 1*x 4*z4) : ℝ) = u 4 * (z4 - 1) := by linear_combination Ey4 - z4 * Ex4
  have hN4 : 0 < ((k 2*x 0*x 3*z0*z3 - k 2*x 0*x 3 - k 3*x 1*x 4*z1*z4 + k 3*x 1*x 4) : ℝ) := by have := mul_pos (mul_pos (hd 4) (hx 4)) hs4; linear_combination this + (-1 : ℝ) * eN4
  have hU4 : 0 < ((k 2*x 0*x 3*z0*z3 - k 2*x 0*x 3*z4 - k 3*x 1*x 4*z1*z4 + k 3*x 1*x 4*z4) : ℝ) := by have := mul_pos (hu 4) hs4; linear_combination this + (-1 : ℝ) * eU4
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hN0)
  have t1 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hzp2 hzp2) hN0)
  have t3 := (mul_pos (mul_pos hzp0 hs2) hU0)
  have t4 := (mul_pos (mul_pos hs0 hs2) hU0)
  have t5 := (mul_pos (mul_pos hzp0 hzp0) hN2)
  have t6 := (mul_pos (mul_pos hs2 hs2) hN2)
  have t7 := (mul_pos (mul_pos hs0 hzp2) hU2)
  have t8 := (mul_pos (mul_pos hs0 hs2) hU2)
  have t9 := (mul_pos (mul_pos hzp0 hs0) hN3)
  have t10 := (mul_pos (mul_pos hzp2 hzp2) hN3)
  have t11 := (mul_pos (mul_pos hzp2 hs2) hN3)
  have t12 := (mul_pos (mul_pos hzp3 hzp3) hU3)
  have t13 := (mul_pos (mul_pos hzp3 hs3) hU3)
  have t14 := (mul_pos (mul_pos hzp0 hs3) hU4)
  have t15 := (mul_pos (mul_pos hs0 hs3) hU4)
  have t16 := (mul_pos (mul_pos hzp0 hs3) hkp2)
  have t17 := (mul_pos (mul_pos hs0 hzp2) hkp2)
  have t18 := (mul_pos (mul_pos hs0 hzp3) hkp2)
  have t19 := (mul_pos (mul_pos hs3 hs3) hkp2)
  have t20 := (mul_pos (mul_pos hs3 hzp4) hkp2)
  have t21 := (mul_pos (mul_pos hs0 hs2) hkp3)
  have t22 := (mul_pos (mul_pos hs1 hzp4) hkp3)
  have t23 := (mul_pos (mul_pos hzp2 hs4) hkp3)
  have t24 := (mul_pos (mul_pos hs2 hs4) hkp3)
  have t25 := (mul_pos (mul_pos hzp3 hs3) hkp3)
  have t26 := (mul_pos (mul_pos hzp3 hs4) hkp3)
  have key : (0:ℝ) < 0 := by linear_combination (1/16 : ℝ) * t0 + (1/16 : ℝ) * t1 + (1/16 : ℝ) * t2 + (1/8 : ℝ) * t3 + (1/8 : ℝ) * t4 + (1/4 : ℝ) * t5 + (1/8 : ℝ) * t6 + (1/4 : ℝ) * t7 + (1/4 : ℝ) * t8 + (1/8 : ℝ) * t9 + (1/16 : ℝ) * t10 + (1/8 : ℝ) * t11 + (1/16 : ℝ) * t12 + (1/16 : ℝ) * t13 + (1/16 : ℝ) * t14 + (1/16 : ℝ) * t15 + (1/8 : ℝ) * t16 + (1/8 : ℝ) * t17 + (1/8 : ℝ) * t18 + (1/16 : ℝ) * t19 + (1/16 : ℝ) * t20 + (1/8 : ℝ) * t21 + (1/4 : ℝ) * t22 + (3/16 : ℝ) * t23 + (3/16 : ℝ) * t24 + (1/16 : ℝ) * t25 + (1/16 : ℝ) * t26
  exact absurd key (lt_irrefl 0)

end CSTR.KKGQ_342
