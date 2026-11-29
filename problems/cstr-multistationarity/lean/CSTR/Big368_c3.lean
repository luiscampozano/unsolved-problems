import CSTR.Field

namespace CSTR.Big368

set_option maxHeartbeats 40000000 in
theorem case_368_cmmmmmp (k : Fin 4 → ℝ) (u d x y : Fin 6 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) (h2 : y 2 < x 2) (h3 : y 3 < x 3) (h4 : y 4 < x 4) (h5 : x 5 < y 5) : False := by
  have := hk 0; have := hx 0; have := hy 0; have := hx 1; have := hy 1; have := hx 2; have := hy 2; have := hx 3; have := hy 3; have := hx 4; have := hy 4; have := hx 5; have := hy 5
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex2 : u 2 - d 2 * x 2 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey2 : u 2 - d 2 * y 2 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex3 : u 3 - d 3 * x 3 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey3 : u 3 - d 3 * y 3 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex4 : u 4 - d 4 * x 4 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey4 : u 4 - d 4 * y 4 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex5 : u 5 - d 5 * x 5 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey5 : u 5 - d 5 * y 5 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  obtain ⟨z0, hz0, hzp0⟩ : ∃ z, y 0 = z * x 0 ∧ 0 < z := ⟨y 0 / x 0, by field_simp, div_pos (hy 0) (hx 0)⟩
  rw [hz0] at Ey0 Ey1 h0
  have hs0 : 0 < -1 * (z0 - 1) := by have := lt_of_mul_lt_mul_right (show z0 * x 0 < 1 * x 0 by linarith) (le_of_lt (hx 0)); linarith
  obtain ⟨z1, hz1, hzp1⟩ : ∃ z, y 1 = z * x 1 ∧ 0 < z := ⟨y 1 / x 1, by field_simp, div_pos (hy 1) (hx 1)⟩
  rw [hz1] at Ey0 Ey1 h1
  have hs1 : 0 < -1 * (z1 - 1) := by have := lt_of_mul_lt_mul_right (show z1 * x 1 < 1 * x 1 by linarith) (le_of_lt (hx 1)); linarith
  obtain ⟨z2, hz2, hzp2⟩ : ∃ z, y 2 = z * x 2 ∧ 0 < z := ⟨y 2 / x 2, by field_simp, div_pos (hy 2) (hx 2)⟩
  rw [hz2] at Ey2 Ey3 Ey4 Ey5 h2
  have hs2 : 0 < -1 * (z2 - 1) := by have := lt_of_mul_lt_mul_right (show z2 * x 2 < 1 * x 2 by linarith) (le_of_lt (hx 2)); linarith
  obtain ⟨z3, hz3, hzp3⟩ : ∃ z, y 3 = z * x 3 ∧ 0 < z := ⟨y 3 / x 3, by field_simp, div_pos (hy 3) (hx 3)⟩
  rw [hz3] at Ey2 Ey3 Ey4 Ey5 h3
  have hs3 : 0 < -1 * (z3 - 1) := by have := lt_of_mul_lt_mul_right (show z3 * x 3 < 1 * x 3 by linarith) (le_of_lt (hx 3)); linarith
  obtain ⟨z4, hz4, hzp4⟩ : ∃ z, y 4 = z * x 4 ∧ 0 < z := ⟨y 4 / x 4, by field_simp, div_pos (hy 4) (hx 4)⟩
  rw [hz4] at Ey2 Ey3 Ey4 Ey5 h4
  have hs4 : 0 < -1 * (z4 - 1) := by have := lt_of_mul_lt_mul_right (show z4 * x 4 < 1 * x 4 by linarith) (le_of_lt (hx 4)); linarith
  obtain ⟨z5, hz5, hzp5⟩ : ∃ z, y 5 = z * x 5 ∧ 0 < z := ⟨y 5 / x 5, by field_simp, div_pos (hy 5) (hx 5)⟩
  rw [hz5] at Ey2 Ey3 Ey4 Ey5 h5
  have hs5 : 0 < 1 * (z5 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 5 < z5 * x 5 by linarith) (le_of_lt (hx 5)); linarith
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 2*x 3) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 4*x 5) : ℝ) := by have := hk 3; positivity
  have eN0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z0 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linear_combination this + (1 : ℝ) * eN0
  have hU0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2*z0 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z0) : ℝ) := by have := mul_pos (hu 0) hs0; linear_combination this + (1 : ℝ) * eU0
  have eN1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2*z1 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linear_combination this + (1 : ℝ) * eN1
  have hU1 : 0 < ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z1 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1*z1) : ℝ) := by have := mul_pos (hu 1) hs1; linear_combination this + (1 : ℝ) * eU1
  have eN2 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = d 2 * x 2 * (z2 - 1) := by linear_combination Ey2 - Ex2
  have eU2 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z2 - k 3*x 4*x 5*z2 + k 3*x 4*x 5*z4*z5) : ℝ) = u 2 * (z2 - 1) := by linear_combination Ey2 - z2 * Ex2
  have hN2 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 2) (hx 2)) hs2; linear_combination this + (1 : ℝ) * eN2
  have hU2 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z2 + k 3*x 4*x 5*z2 - k 3*x 4*x 5*z4*z5) : ℝ) := by have := mul_pos (hu 2) hs2; linear_combination this + (1 : ℝ) * eU2
  have eN3 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = d 3 * x 3 * (z3 - 1) := by linear_combination Ey3 - Ex3
  have eU3 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z3 - k 3*x 4*x 5*z3 + k 3*x 4*x 5*z4*z5) : ℝ) = u 3 * (z3 - 1) := by linear_combination Ey3 - z3 * Ex3
  have hN3 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 3) (hx 3)) hs3; linear_combination this + (1 : ℝ) * eN3
  have hU3 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z3 + k 3*x 4*x 5*z3 - k 3*x 4*x 5*z4*z5) : ℝ) := by have := mul_pos (hu 3) hs3; linear_combination this + (1 : ℝ) * eU3
  have eN4 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 4 * x 4 * (z4 - 1) := by linear_combination Ey4 - Ex4
  have eU4 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z4 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z4) : ℝ) = u 4 * (z4 - 1) := by linear_combination Ey4 - z4 * Ex4
  have hN4 : 0 < ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 4) (hx 4)) hs4; linear_combination this + (1 : ℝ) * eN4
  have hU4 : 0 < ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z4 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5*z4) : ℝ) := by have := mul_pos (hu 4) hs4; linear_combination this + (1 : ℝ) * eU4
  have eN5 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 5 * x 5 * (z5 - 1) := by linear_combination Ey5 - Ex5
  have eU5 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z5 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) = u 5 * (z5 - 1) := by linear_combination Ey5 - z5 * Ex5
  have hN5 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 5) (hx 5)) hs5; linear_combination this + (-1 : ℝ) * eN5
  have hU5 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z5 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) := by have := mul_pos (hu 5) hs5; linear_combination this + (-1 : ℝ) * eU5
  have t0 := hN0
  have t1 := hN1
  have key : (0:ℝ) < 0 := by linear_combination (1/2 : ℝ) * t0 + (1/2 : ℝ) * t1
  exact absurd key (lt_irrefl 0)

set_option maxHeartbeats 40000000 in
theorem case_368_cmmmppp (k : Fin 4 → ℝ) (u d x y : Fin 6 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) (h2 : y 2 < x 2) (h3 : x 3 < y 3) (h4 : x 4 < y 4) (h5 : x 5 < y 5) : False := by
  have := hk 0; have := hx 0; have := hy 0; have := hx 1; have := hy 1; have := hx 2; have := hy 2; have := hx 3; have := hy 3; have := hx 4; have := hy 4; have := hx 5; have := hy 5
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex2 : u 2 - d 2 * x 2 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey2 : u 2 - d 2 * y 2 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex3 : u 3 - d 3 * x 3 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey3 : u 3 - d 3 * y 3 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex4 : u 4 - d 4 * x 4 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey4 : u 4 - d 4 * y 4 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex5 : u 5 - d 5 * x 5 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey5 : u 5 - d 5 * y 5 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  obtain ⟨z0, hz0, hzp0⟩ : ∃ z, y 0 = z * x 0 ∧ 0 < z := ⟨y 0 / x 0, by field_simp, div_pos (hy 0) (hx 0)⟩
  rw [hz0] at Ey0 Ey1 h0
  have hs0 : 0 < -1 * (z0 - 1) := by have := lt_of_mul_lt_mul_right (show z0 * x 0 < 1 * x 0 by linarith) (le_of_lt (hx 0)); linarith
  obtain ⟨z1, hz1, hzp1⟩ : ∃ z, y 1 = z * x 1 ∧ 0 < z := ⟨y 1 / x 1, by field_simp, div_pos (hy 1) (hx 1)⟩
  rw [hz1] at Ey0 Ey1 h1
  have hs1 : 0 < -1 * (z1 - 1) := by have := lt_of_mul_lt_mul_right (show z1 * x 1 < 1 * x 1 by linarith) (le_of_lt (hx 1)); linarith
  obtain ⟨z2, hz2, hzp2⟩ : ∃ z, y 2 = z * x 2 ∧ 0 < z := ⟨y 2 / x 2, by field_simp, div_pos (hy 2) (hx 2)⟩
  rw [hz2] at Ey2 Ey3 Ey4 Ey5 h2
  have hs2 : 0 < -1 * (z2 - 1) := by have := lt_of_mul_lt_mul_right (show z2 * x 2 < 1 * x 2 by linarith) (le_of_lt (hx 2)); linarith
  obtain ⟨z3, hz3, hzp3⟩ : ∃ z, y 3 = z * x 3 ∧ 0 < z := ⟨y 3 / x 3, by field_simp, div_pos (hy 3) (hx 3)⟩
  rw [hz3] at Ey2 Ey3 Ey4 Ey5 h3
  have hs3 : 0 < 1 * (z3 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 3 < z3 * x 3 by linarith) (le_of_lt (hx 3)); linarith
  obtain ⟨z4, hz4, hzp4⟩ : ∃ z, y 4 = z * x 4 ∧ 0 < z := ⟨y 4 / x 4, by field_simp, div_pos (hy 4) (hx 4)⟩
  rw [hz4] at Ey2 Ey3 Ey4 Ey5 h4
  have hs4 : 0 < 1 * (z4 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 4 < z4 * x 4 by linarith) (le_of_lt (hx 4)); linarith
  obtain ⟨z5, hz5, hzp5⟩ : ∃ z, y 5 = z * x 5 ∧ 0 < z := ⟨y 5 / x 5, by field_simp, div_pos (hy 5) (hx 5)⟩
  rw [hz5] at Ey2 Ey3 Ey4 Ey5 h5
  have hs5 : 0 < 1 * (z5 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 5 < z5 * x 5 by linarith) (le_of_lt (hx 5)); linarith
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 2*x 3) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 4*x 5) : ℝ) := by have := hk 3; positivity
  have eN0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z0 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linear_combination this + (1 : ℝ) * eN0
  have hU0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2*z0 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z0) : ℝ) := by have := mul_pos (hu 0) hs0; linear_combination this + (1 : ℝ) * eU0
  have eN1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2*z1 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linear_combination this + (1 : ℝ) * eN1
  have hU1 : 0 < ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z1 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1*z1) : ℝ) := by have := mul_pos (hu 1) hs1; linear_combination this + (1 : ℝ) * eU1
  have eN2 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = d 2 * x 2 * (z2 - 1) := by linear_combination Ey2 - Ex2
  have eU2 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z2 - k 3*x 4*x 5*z2 + k 3*x 4*x 5*z4*z5) : ℝ) = u 2 * (z2 - 1) := by linear_combination Ey2 - z2 * Ex2
  have hN2 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 2) (hx 2)) hs2; linear_combination this + (1 : ℝ) * eN2
  have hU2 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z2 + k 3*x 4*x 5*z2 - k 3*x 4*x 5*z4*z5) : ℝ) := by have := mul_pos (hu 2) hs2; linear_combination this + (1 : ℝ) * eU2
  have eN3 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = d 3 * x 3 * (z3 - 1) := by linear_combination Ey3 - Ex3
  have eU3 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z3 - k 3*x 4*x 5*z3 + k 3*x 4*x 5*z4*z5) : ℝ) = u 3 * (z3 - 1) := by linear_combination Ey3 - z3 * Ex3
  have hN3 : 0 < ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 3) (hx 3)) hs3; linear_combination this + (-1 : ℝ) * eN3
  have hU3 : 0 < ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z3 - k 3*x 4*x 5*z3 + k 3*x 4*x 5*z4*z5) : ℝ) := by have := mul_pos (hu 3) hs3; linear_combination this + (-1 : ℝ) * eU3
  have eN4 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 4 * x 4 * (z4 - 1) := by linear_combination Ey4 - Ex4
  have eU4 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z4 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z4) : ℝ) = u 4 * (z4 - 1) := by linear_combination Ey4 - z4 * Ex4
  have hN4 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 4) (hx 4)) hs4; linear_combination this + (-1 : ℝ) * eN4
  have hU4 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z4 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z4) : ℝ) := by have := mul_pos (hu 4) hs4; linear_combination this + (-1 : ℝ) * eU4
  have eN5 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 5 * x 5 * (z5 - 1) := by linear_combination Ey5 - Ex5
  have eU5 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z5 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) = u 5 * (z5 - 1) := by linear_combination Ey5 - z5 * Ex5
  have hN5 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 5) (hx 5)) hs5; linear_combination this + (-1 : ℝ) * eN5
  have hU5 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z5 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) := by have := mul_pos (hu 5) hs5; linear_combination this + (-1 : ℝ) * eU5
  have t0 := hN0
  have t1 := hN1
  have key : (0:ℝ) < 0 := by linear_combination (1/2 : ℝ) * t0 + (1/2 : ℝ) * t1
  exact absurd key (lt_irrefl 0)

set_option maxHeartbeats 40000000 in
theorem case_368_cmmzpzp (k : Fin 4 → ℝ) (u d x y : Fin 6 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) (h2 : y 2 = x 2) (h3 : x 3 < y 3) (h4 : y 4 = x 4) (h5 : x 5 < y 5) : False := by
  have := hk 0; have := hx 0; have := hy 0; have := hx 1; have := hy 1; have := hx 2; have := hy 2; have := hx 3; have := hy 3; have := hx 4; have := hy 4; have := hx 5; have := hy 5
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex2 : u 2 - d 2 * x 2 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey2 : u 2 - d 2 * y 2 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex3 : u 3 - d 3 * x 3 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey3 : u 3 - d 3 * y 3 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex4 : u 4 - d 4 * x 4 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey4 : u 4 - d 4 * y 4 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex5 : u 5 - d 5 * x 5 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey5 : u 5 - d 5 * y 5 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  obtain ⟨z0, hz0, hzp0⟩ : ∃ z, y 0 = z * x 0 ∧ 0 < z := ⟨y 0 / x 0, by field_simp, div_pos (hy 0) (hx 0)⟩
  rw [hz0] at Ey0 Ey1 h0
  have hs0 : 0 < -1 * (z0 - 1) := by have := lt_of_mul_lt_mul_right (show z0 * x 0 < 1 * x 0 by linarith) (le_of_lt (hx 0)); linarith
  obtain ⟨z1, hz1, hzp1⟩ : ∃ z, y 1 = z * x 1 ∧ 0 < z := ⟨y 1 / x 1, by field_simp, div_pos (hy 1) (hx 1)⟩
  rw [hz1] at Ey0 Ey1 h1
  have hs1 : 0 < -1 * (z1 - 1) := by have := lt_of_mul_lt_mul_right (show z1 * x 1 < 1 * x 1 by linarith) (le_of_lt (hx 1)); linarith
  rw [h2] at Ey2 Ey3 Ey4 Ey5
  obtain ⟨z3, hz3, hzp3⟩ : ∃ z, y 3 = z * x 3 ∧ 0 < z := ⟨y 3 / x 3, by field_simp, div_pos (hy 3) (hx 3)⟩
  rw [hz3] at Ey2 Ey3 Ey4 Ey5 h3
  have hs3 : 0 < 1 * (z3 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 3 < z3 * x 3 by linarith) (le_of_lt (hx 3)); linarith
  rw [h4] at Ey2 Ey3 Ey4 Ey5
  obtain ⟨z5, hz5, hzp5⟩ : ∃ z, y 5 = z * x 5 ∧ 0 < z := ⟨y 5 / x 5, by field_simp, div_pos (hy 5) (hx 5)⟩
  rw [hz5] at Ey2 Ey3 Ey4 Ey5 h5
  have hs5 : 0 < 1 * (z5 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 5 < z5 * x 5 by linarith) (le_of_lt (hx 5)); linarith
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 2*x 3) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 4*x 5) : ℝ) := by have := hk 3; positivity
  have eN0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z0 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linear_combination this + (1 : ℝ) * eN0
  have hU0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2*z0 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z0) : ℝ) := by have := mul_pos (hu 0) hs0; linear_combination this + (1 : ℝ) * eU0
  have eN1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2*z1 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linear_combination this + (1 : ℝ) * eN1
  have hU1 : 0 < ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z1 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1*z1) : ℝ) := by have := mul_pos (hu 1) hs1; linear_combination this + (1 : ℝ) * eU1
  have zN2 : ((-k 2*x 2*x 3*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z5 - k 3*x 4*x 5) : ℝ) = 0 := by linear_combination Ey2 - Ex2
  have eN3 : ((-k 2*x 2*x 3*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z5 - k 3*x 4*x 5) : ℝ) = d 3 * x 3 * (z3 - 1) := by linear_combination Ey3 - Ex3
  have eU3 : ((-k 3*x 4*x 5*z3 + k 3*x 4*x 5*z5) : ℝ) = u 3 * (z3 - 1) := by linear_combination Ey3 - z3 * Ex3
  have hN3 : 0 < ((-k 2*x 2*x 3*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z5 - k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 3) (hx 3)) hs3; linear_combination this + (-1 : ℝ) * eN3
  have hU3 : 0 < ((-k 3*x 4*x 5*z3 + k 3*x 4*x 5*z5) : ℝ) := by have := mul_pos (hu 3) hs3; linear_combination this + (-1 : ℝ) * eU3
  have zN4 : ((k 2*x 2*x 3*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z5 + k 3*x 4*x 5) : ℝ) = 0 := by linear_combination Ey4 - Ex4
  have eN5 : ((k 2*x 2*x 3*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z5 + k 3*x 4*x 5) : ℝ) = d 5 * x 5 * (z5 - 1) := by linear_combination Ey5 - Ex5
  have eU5 : ((k 2*x 2*x 3*z3 - k 2*x 2*x 3*z5) : ℝ) = u 5 * (z5 - 1) := by linear_combination Ey5 - z5 * Ex5
  have hN5 : 0 < ((k 2*x 2*x 3*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 5) (hx 5)) hs5; linear_combination this + (-1 : ℝ) * eN5
  have hU5 : 0 < ((k 2*x 2*x 3*z3 - k 2*x 2*x 3*z5) : ℝ) := by have := mul_pos (hu 5) hs5; linear_combination this + (-1 : ℝ) * eU5
  have t0 := hN0
  have t1 := hN1
  have key : (0:ℝ) < 0 := by linear_combination (1/2 : ℝ) * t0 + (1/2 : ℝ) * t1
  exact absurd key (lt_irrefl 0)

set_option maxHeartbeats 40000000 in
theorem case_368_cmmppmp (k : Fin 4 → ℝ) (u d x y : Fin 6 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) (h2 : x 2 < y 2) (h3 : x 3 < y 3) (h4 : y 4 < x 4) (h5 : x 5 < y 5) : False := by
  have := hk 0; have := hx 0; have := hy 0; have := hx 1; have := hy 1; have := hx 2; have := hy 2; have := hx 3; have := hy 3; have := hx 4; have := hy 4; have := hx 5; have := hy 5
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex2 : u 2 - d 2 * x 2 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey2 : u 2 - d 2 * y 2 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex3 : u 3 - d 3 * x 3 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey3 : u 3 - d 3 * y 3 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex4 : u 4 - d 4 * x 4 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey4 : u 4 - d 4 * y 4 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex5 : u 5 - d 5 * x 5 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey5 : u 5 - d 5 * y 5 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  obtain ⟨z0, hz0, hzp0⟩ : ∃ z, y 0 = z * x 0 ∧ 0 < z := ⟨y 0 / x 0, by field_simp, div_pos (hy 0) (hx 0)⟩
  rw [hz0] at Ey0 Ey1 h0
  have hs0 : 0 < -1 * (z0 - 1) := by have := lt_of_mul_lt_mul_right (show z0 * x 0 < 1 * x 0 by linarith) (le_of_lt (hx 0)); linarith
  obtain ⟨z1, hz1, hzp1⟩ : ∃ z, y 1 = z * x 1 ∧ 0 < z := ⟨y 1 / x 1, by field_simp, div_pos (hy 1) (hx 1)⟩
  rw [hz1] at Ey0 Ey1 h1
  have hs1 : 0 < -1 * (z1 - 1) := by have := lt_of_mul_lt_mul_right (show z1 * x 1 < 1 * x 1 by linarith) (le_of_lt (hx 1)); linarith
  obtain ⟨z2, hz2, hzp2⟩ : ∃ z, y 2 = z * x 2 ∧ 0 < z := ⟨y 2 / x 2, by field_simp, div_pos (hy 2) (hx 2)⟩
  rw [hz2] at Ey2 Ey3 Ey4 Ey5 h2
  have hs2 : 0 < 1 * (z2 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 2 < z2 * x 2 by linarith) (le_of_lt (hx 2)); linarith
  obtain ⟨z3, hz3, hzp3⟩ : ∃ z, y 3 = z * x 3 ∧ 0 < z := ⟨y 3 / x 3, by field_simp, div_pos (hy 3) (hx 3)⟩
  rw [hz3] at Ey2 Ey3 Ey4 Ey5 h3
  have hs3 : 0 < 1 * (z3 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 3 < z3 * x 3 by linarith) (le_of_lt (hx 3)); linarith
  obtain ⟨z4, hz4, hzp4⟩ : ∃ z, y 4 = z * x 4 ∧ 0 < z := ⟨y 4 / x 4, by field_simp, div_pos (hy 4) (hx 4)⟩
  rw [hz4] at Ey2 Ey3 Ey4 Ey5 h4
  have hs4 : 0 < -1 * (z4 - 1) := by have := lt_of_mul_lt_mul_right (show z4 * x 4 < 1 * x 4 by linarith) (le_of_lt (hx 4)); linarith
  obtain ⟨z5, hz5, hzp5⟩ : ∃ z, y 5 = z * x 5 ∧ 0 < z := ⟨y 5 / x 5, by field_simp, div_pos (hy 5) (hx 5)⟩
  rw [hz5] at Ey2 Ey3 Ey4 Ey5 h5
  have hs5 : 0 < 1 * (z5 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 5 < z5 * x 5 by linarith) (le_of_lt (hx 5)); linarith
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 2*x 3) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 4*x 5) : ℝ) := by have := hk 3; positivity
  have eN0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z0 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linear_combination this + (1 : ℝ) * eN0
  have hU0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2*z0 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z0) : ℝ) := by have := mul_pos (hu 0) hs0; linear_combination this + (1 : ℝ) * eU0
  have eN1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2*z1 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linear_combination this + (1 : ℝ) * eN1
  have hU1 : 0 < ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z1 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1*z1) : ℝ) := by have := mul_pos (hu 1) hs1; linear_combination this + (1 : ℝ) * eU1
  have eN2 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = d 2 * x 2 * (z2 - 1) := by linear_combination Ey2 - Ex2
  have eU2 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z2 - k 3*x 4*x 5*z2 + k 3*x 4*x 5*z4*z5) : ℝ) = u 2 * (z2 - 1) := by linear_combination Ey2 - z2 * Ex2
  have hN2 : 0 < ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 2) (hx 2)) hs2; linear_combination this + (-1 : ℝ) * eN2
  have hU2 : 0 < ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z2 - k 3*x 4*x 5*z2 + k 3*x 4*x 5*z4*z5) : ℝ) := by have := mul_pos (hu 2) hs2; linear_combination this + (-1 : ℝ) * eU2
  have eN3 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = d 3 * x 3 * (z3 - 1) := by linear_combination Ey3 - Ex3
  have eU3 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z3 - k 3*x 4*x 5*z3 + k 3*x 4*x 5*z4*z5) : ℝ) = u 3 * (z3 - 1) := by linear_combination Ey3 - z3 * Ex3
  have hN3 : 0 < ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 3) (hx 3)) hs3; linear_combination this + (-1 : ℝ) * eN3
  have hU3 : 0 < ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z3 - k 3*x 4*x 5*z3 + k 3*x 4*x 5*z4*z5) : ℝ) := by have := mul_pos (hu 3) hs3; linear_combination this + (-1 : ℝ) * eU3
  have eN4 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 4 * x 4 * (z4 - 1) := by linear_combination Ey4 - Ex4
  have eU4 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z4 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z4) : ℝ) = u 4 * (z4 - 1) := by linear_combination Ey4 - z4 * Ex4
  have hN4 : 0 < ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 4) (hx 4)) hs4; linear_combination this + (1 : ℝ) * eN4
  have hU4 : 0 < ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z4 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5*z4) : ℝ) := by have := mul_pos (hu 4) hs4; linear_combination this + (1 : ℝ) * eU4
  have eN5 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 5 * x 5 * (z5 - 1) := by linear_combination Ey5 - Ex5
  have eU5 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z5 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) = u 5 * (z5 - 1) := by linear_combination Ey5 - z5 * Ex5
  have hN5 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 5) (hx 5)) hs5; linear_combination this + (-1 : ℝ) * eN5
  have hU5 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z5 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) := by have := mul_pos (hu 5) hs5; linear_combination this + (-1 : ℝ) * eU5
  have t0 := hN0
  have t1 := hN1
  have key : (0:ℝ) < 0 := by linear_combination (1/2 : ℝ) * t0 + (1/2 : ℝ) * t1
  exact absurd key (lt_irrefl 0)

set_option maxHeartbeats 40000000 in
theorem case_368_cmzmzpp (k : Fin 4 → ℝ) (u d x y : Fin 6 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) (h2 : y 2 < x 2) (h3 : y 3 = x 3) (h4 : x 4 < y 4) (h5 : x 5 < y 5) : False := by
  have := hk 0; have := hx 0; have := hy 0; have := hx 1; have := hy 1; have := hx 2; have := hy 2; have := hx 3; have := hy 3; have := hx 4; have := hy 4; have := hx 5; have := hy 5
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex2 : u 2 - d 2 * x 2 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey2 : u 2 - d 2 * y 2 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex3 : u 3 - d 3 * x 3 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey3 : u 3 - d 3 * y 3 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex4 : u 4 - d 4 * x 4 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey4 : u 4 - d 4 * y 4 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex5 : u 5 - d 5 * x 5 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey5 : u 5 - d 5 * y 5 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  obtain ⟨z0, hz0, hzp0⟩ : ∃ z, y 0 = z * x 0 ∧ 0 < z := ⟨y 0 / x 0, by field_simp, div_pos (hy 0) (hx 0)⟩
  rw [hz0] at Ey0 Ey1 h0
  have hs0 : 0 < -1 * (z0 - 1) := by have := lt_of_mul_lt_mul_right (show z0 * x 0 < 1 * x 0 by linarith) (le_of_lt (hx 0)); linarith
  rw [h1] at Ey0 Ey1
  obtain ⟨z2, hz2, hzp2⟩ : ∃ z, y 2 = z * x 2 ∧ 0 < z := ⟨y 2 / x 2, by field_simp, div_pos (hy 2) (hx 2)⟩
  rw [hz2] at Ey2 Ey3 Ey4 Ey5 h2
  have hs2 : 0 < -1 * (z2 - 1) := by have := lt_of_mul_lt_mul_right (show z2 * x 2 < 1 * x 2 by linarith) (le_of_lt (hx 2)); linarith
  rw [h3] at Ey2 Ey3 Ey4 Ey5
  obtain ⟨z4, hz4, hzp4⟩ : ∃ z, y 4 = z * x 4 ∧ 0 < z := ⟨y 4 / x 4, by field_simp, div_pos (hy 4) (hx 4)⟩
  rw [hz4] at Ey2 Ey3 Ey4 Ey5 h4
  have hs4 : 0 < 1 * (z4 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 4 < z4 * x 4 by linarith) (le_of_lt (hx 4)); linarith
  obtain ⟨z5, hz5, hzp5⟩ : ∃ z, y 5 = z * x 5 ∧ 0 < z := ⟨y 5 / x 5, by field_simp, div_pos (hy 5) (hx 5)⟩
  rw [hz5] at Ey2 Ey3 Ey4 Ey5 h5
  have hs5 : 0 < 1 * (z5 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 5 < z5 * x 5 by linarith) (le_of_lt (hx 5)); linarith
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 2*x 3) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 4*x 5) : ℝ) := by have := hk 3; positivity
  have eN0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0 - k 1*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0 + k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linear_combination this + (1 : ℝ) * eN0
  have hU0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2*z0) : ℝ) := by have := mul_pos (hu 0) hs0; linear_combination this + (1 : ℝ) * eU0
  have zN1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0 + k 1*x 0*x 1) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have eN2 : ((-k 2*x 2*x 3*z2 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = d 2 * x 2 * (z2 - 1) := by linear_combination Ey2 - Ex2
  have eU2 : ((-k 3*x 4*x 5*z2 + k 3*x 4*x 5*z4*z5) : ℝ) = u 2 * (z2 - 1) := by linear_combination Ey2 - z2 * Ex2
  have hN2 : 0 < ((k 2*x 2*x 3*z2 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 2) (hx 2)) hs2; linear_combination this + (1 : ℝ) * eN2
  have hU2 : 0 < ((k 3*x 4*x 5*z2 - k 3*x 4*x 5*z4*z5) : ℝ) := by have := mul_pos (hu 2) hs2; linear_combination this + (1 : ℝ) * eU2
  have zN3 : ((-k 2*x 2*x 3*z2 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = 0 := by linear_combination Ey3 - Ex3
  have eN4 : ((k 2*x 2*x 3*z2 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 4 * x 4 * (z4 - 1) := by linear_combination Ey4 - Ex4
  have eU4 : ((k 2*x 2*x 3*z2 - k 2*x 2*x 3*z4 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z4) : ℝ) = u 4 * (z4 - 1) := by linear_combination Ey4 - z4 * Ex4
  have hN4 : 0 < ((k 2*x 2*x 3*z2 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 4) (hx 4)) hs4; linear_combination this + (-1 : ℝ) * eN4
  have hU4 : 0 < ((k 2*x 2*x 3*z2 - k 2*x 2*x 3*z4 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z4) : ℝ) := by have := mul_pos (hu 4) hs4; linear_combination this + (-1 : ℝ) * eU4
  have eN5 : ((k 2*x 2*x 3*z2 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 5 * x 5 * (z5 - 1) := by linear_combination Ey5 - Ex5
  have eU5 : ((k 2*x 2*x 3*z2 - k 2*x 2*x 3*z5 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) = u 5 * (z5 - 1) := by linear_combination Ey5 - z5 * Ex5
  have hN5 : 0 < ((k 2*x 2*x 3*z2 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 5) (hx 5)) hs5; linear_combination this + (-1 : ℝ) * eN5
  have hU5 : 0 < ((k 2*x 2*x 3*z2 - k 2*x 2*x 3*z5 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) := by have := mul_pos (hu 5) hs5; linear_combination this + (-1 : ℝ) * eU5
  have t0 := hN0
  have q0 := mul_eq_zero_of_right ((1) : ℝ) zN1
  have key : (0:ℝ) < 0 := by linear_combination (1 : ℝ) * t0 + (1 : ℝ) * q0
  exact absurd key (lt_irrefl 0)

set_option maxHeartbeats 40000000 in
theorem case_368_cmzzzzp (k : Fin 4 → ℝ) (u d x y : Fin 6 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) (h2 : y 2 = x 2) (h3 : y 3 = x 3) (h4 : y 4 = x 4) (h5 : x 5 < y 5) : False := by
  have := hk 0; have := hx 0; have := hy 0; have := hx 1; have := hy 1; have := hx 2; have := hy 2; have := hx 3; have := hy 3; have := hx 4; have := hy 4; have := hx 5; have := hy 5
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex2 : u 2 - d 2 * x 2 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey2 : u 2 - d 2 * y 2 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex3 : u 3 - d 3 * x 3 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey3 : u 3 - d 3 * y 3 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex4 : u 4 - d 4 * x 4 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey4 : u 4 - d 4 * y 4 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex5 : u 5 - d 5 * x 5 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey5 : u 5 - d 5 * y 5 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  obtain ⟨z0, hz0, hzp0⟩ : ∃ z, y 0 = z * x 0 ∧ 0 < z := ⟨y 0 / x 0, by field_simp, div_pos (hy 0) (hx 0)⟩
  rw [hz0] at Ey0 Ey1 h0
  have hs0 : 0 < -1 * (z0 - 1) := by have := lt_of_mul_lt_mul_right (show z0 * x 0 < 1 * x 0 by linarith) (le_of_lt (hx 0)); linarith
  rw [h1] at Ey0 Ey1
  rw [h2] at Ey2 Ey3 Ey4 Ey5
  rw [h3] at Ey2 Ey3 Ey4 Ey5
  rw [h4] at Ey2 Ey3 Ey4 Ey5
  obtain ⟨z5, hz5, hzp5⟩ : ∃ z, y 5 = z * x 5 ∧ 0 < z := ⟨y 5 / x 5, by field_simp, div_pos (hy 5) (hx 5)⟩
  rw [hz5] at Ey2 Ey3 Ey4 Ey5 h5
  have hs5 : 0 < 1 * (z5 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 5 < z5 * x 5 by linarith) (le_of_lt (hx 5)); linarith
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 2*x 3) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 4*x 5) : ℝ) := by have := hk 3; positivity
  have eN0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0 - k 1*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0 + k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linear_combination this + (1 : ℝ) * eN0
  have hU0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2*z0) : ℝ) := by have := mul_pos (hu 0) hs0; linear_combination this + (1 : ℝ) * eU0
  have zN1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0 + k 1*x 0*x 1) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have zN2 : ((k 3*x 4*x 5*z5 - k 3*x 4*x 5) : ℝ) = 0 := by linear_combination Ey2 - Ex2
  have zN3 : ((k 3*x 4*x 5*z5 - k 3*x 4*x 5) : ℝ) = 0 := by linear_combination Ey3 - Ex3
  have zN4 : ((-k 3*x 4*x 5*z5 + k 3*x 4*x 5) : ℝ) = 0 := by linear_combination Ey4 - Ex4
  have eN5 : ((-k 3*x 4*x 5*z5 + k 3*x 4*x 5) : ℝ) = d 5 * x 5 * (z5 - 1) := by linear_combination Ey5 - Ex5
  have eU5 : ((-k 2*x 2*x 3*z5 + k 2*x 2*x 3) : ℝ) = u 5 * (z5 - 1) := by linear_combination Ey5 - z5 * Ex5
  have hN5 : 0 < ((-k 3*x 4*x 5*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 5) (hx 5)) hs5; linear_combination this + (-1 : ℝ) * eN5
  have hU5 : 0 < ((-k 2*x 2*x 3*z5 + k 2*x 2*x 3) : ℝ) := by have := mul_pos (hu 5) hs5; linear_combination this + (-1 : ℝ) * eU5
  have t0 := hN0
  have q0 := mul_eq_zero_of_right ((1) : ℝ) zN1
  have key : (0:ℝ) < 0 := by linear_combination (1 : ℝ) * t0 + (1 : ℝ) * q0
  exact absurd key (lt_irrefl 0)

set_option maxHeartbeats 40000000 in
theorem case_368_cmzpzmp (k : Fin 4 → ℝ) (u d x y : Fin 6 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) (h2 : x 2 < y 2) (h3 : y 3 = x 3) (h4 : y 4 < x 4) (h5 : x 5 < y 5) : False := by
  have := hk 0; have := hx 0; have := hy 0; have := hx 1; have := hy 1; have := hx 2; have := hy 2; have := hx 3; have := hy 3; have := hx 4; have := hy 4; have := hx 5; have := hy 5
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex2 : u 2 - d 2 * x 2 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey2 : u 2 - d 2 * y 2 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex3 : u 3 - d 3 * x 3 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey3 : u 3 - d 3 * y 3 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex4 : u 4 - d 4 * x 4 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey4 : u 4 - d 4 * y 4 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex5 : u 5 - d 5 * x 5 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey5 : u 5 - d 5 * y 5 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  obtain ⟨z0, hz0, hzp0⟩ : ∃ z, y 0 = z * x 0 ∧ 0 < z := ⟨y 0 / x 0, by field_simp, div_pos (hy 0) (hx 0)⟩
  rw [hz0] at Ey0 Ey1 h0
  have hs0 : 0 < -1 * (z0 - 1) := by have := lt_of_mul_lt_mul_right (show z0 * x 0 < 1 * x 0 by linarith) (le_of_lt (hx 0)); linarith
  rw [h1] at Ey0 Ey1
  obtain ⟨z2, hz2, hzp2⟩ : ∃ z, y 2 = z * x 2 ∧ 0 < z := ⟨y 2 / x 2, by field_simp, div_pos (hy 2) (hx 2)⟩
  rw [hz2] at Ey2 Ey3 Ey4 Ey5 h2
  have hs2 : 0 < 1 * (z2 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 2 < z2 * x 2 by linarith) (le_of_lt (hx 2)); linarith
  rw [h3] at Ey2 Ey3 Ey4 Ey5
  obtain ⟨z4, hz4, hzp4⟩ : ∃ z, y 4 = z * x 4 ∧ 0 < z := ⟨y 4 / x 4, by field_simp, div_pos (hy 4) (hx 4)⟩
  rw [hz4] at Ey2 Ey3 Ey4 Ey5 h4
  have hs4 : 0 < -1 * (z4 - 1) := by have := lt_of_mul_lt_mul_right (show z4 * x 4 < 1 * x 4 by linarith) (le_of_lt (hx 4)); linarith
  obtain ⟨z5, hz5, hzp5⟩ : ∃ z, y 5 = z * x 5 ∧ 0 < z := ⟨y 5 / x 5, by field_simp, div_pos (hy 5) (hx 5)⟩
  rw [hz5] at Ey2 Ey3 Ey4 Ey5 h5
  have hs5 : 0 < 1 * (z5 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 5 < z5 * x 5 by linarith) (le_of_lt (hx 5)); linarith
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 2*x 3) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 4*x 5) : ℝ) := by have := hk 3; positivity
  have eN0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0 - k 1*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0 + k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linear_combination this + (1 : ℝ) * eN0
  have hU0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2*z0) : ℝ) := by have := mul_pos (hu 0) hs0; linear_combination this + (1 : ℝ) * eU0
  have zN1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0 + k 1*x 0*x 1) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have eN2 : ((-k 2*x 2*x 3*z2 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = d 2 * x 2 * (z2 - 1) := by linear_combination Ey2 - Ex2
  have eU2 : ((-k 3*x 4*x 5*z2 + k 3*x 4*x 5*z4*z5) : ℝ) = u 2 * (z2 - 1) := by linear_combination Ey2 - z2 * Ex2
  have hN2 : 0 < ((-k 2*x 2*x 3*z2 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 2) (hx 2)) hs2; linear_combination this + (-1 : ℝ) * eN2
  have hU2 : 0 < ((-k 3*x 4*x 5*z2 + k 3*x 4*x 5*z4*z5) : ℝ) := by have := mul_pos (hu 2) hs2; linear_combination this + (-1 : ℝ) * eU2
  have zN3 : ((-k 2*x 2*x 3*z2 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = 0 := by linear_combination Ey3 - Ex3
  have eN4 : ((k 2*x 2*x 3*z2 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 4 * x 4 * (z4 - 1) := by linear_combination Ey4 - Ex4
  have eU4 : ((k 2*x 2*x 3*z2 - k 2*x 2*x 3*z4 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z4) : ℝ) = u 4 * (z4 - 1) := by linear_combination Ey4 - z4 * Ex4
  have hN4 : 0 < ((-k 2*x 2*x 3*z2 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 4) (hx 4)) hs4; linear_combination this + (1 : ℝ) * eN4
  have hU4 : 0 < ((-k 2*x 2*x 3*z2 + k 2*x 2*x 3*z4 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5*z4) : ℝ) := by have := mul_pos (hu 4) hs4; linear_combination this + (1 : ℝ) * eU4
  have eN5 : ((k 2*x 2*x 3*z2 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 5 * x 5 * (z5 - 1) := by linear_combination Ey5 - Ex5
  have eU5 : ((k 2*x 2*x 3*z2 - k 2*x 2*x 3*z5 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) = u 5 * (z5 - 1) := by linear_combination Ey5 - z5 * Ex5
  have hN5 : 0 < ((k 2*x 2*x 3*z2 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 5) (hx 5)) hs5; linear_combination this + (-1 : ℝ) * eN5
  have hU5 : 0 < ((k 2*x 2*x 3*z2 - k 2*x 2*x 3*z5 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) := by have := mul_pos (hu 5) hs5; linear_combination this + (-1 : ℝ) * eU5
  have t0 := hN0
  have q0 := mul_eq_zero_of_right ((1) : ℝ) zN1
  have key : (0:ℝ) < 0 := by linear_combination (1 : ℝ) * t0 + (1 : ℝ) * q0
  exact absurd key (lt_irrefl 0)

set_option maxHeartbeats 40000000 in
theorem case_368_cmpmmpp (k : Fin 4 → ℝ) (u d x y : Fin 6 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) (h2 : y 2 < x 2) (h3 : y 3 < x 3) (h4 : x 4 < y 4) (h5 : x 5 < y 5) : False := by
  have := hk 0; have := hx 0; have := hy 0; have := hx 1; have := hy 1; have := hx 2; have := hy 2; have := hx 3; have := hy 3; have := hx 4; have := hy 4; have := hx 5; have := hy 5
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex2 : u 2 - d 2 * x 2 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey2 : u 2 - d 2 * y 2 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex3 : u 3 - d 3 * x 3 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey3 : u 3 - d 3 * y 3 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex4 : u 4 - d 4 * x 4 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey4 : u 4 - d 4 * y 4 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex5 : u 5 - d 5 * x 5 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey5 : u 5 - d 5 * y 5 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  obtain ⟨z0, hz0, hzp0⟩ : ∃ z, y 0 = z * x 0 ∧ 0 < z := ⟨y 0 / x 0, by field_simp, div_pos (hy 0) (hx 0)⟩
  rw [hz0] at Ey0 Ey1 h0
  have hs0 : 0 < -1 * (z0 - 1) := by have := lt_of_mul_lt_mul_right (show z0 * x 0 < 1 * x 0 by linarith) (le_of_lt (hx 0)); linarith
  obtain ⟨z1, hz1, hzp1⟩ : ∃ z, y 1 = z * x 1 ∧ 0 < z := ⟨y 1 / x 1, by field_simp, div_pos (hy 1) (hx 1)⟩
  rw [hz1] at Ey0 Ey1 h1
  have hs1 : 0 < 1 * (z1 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 1 < z1 * x 1 by linarith) (le_of_lt (hx 1)); linarith
  obtain ⟨z2, hz2, hzp2⟩ : ∃ z, y 2 = z * x 2 ∧ 0 < z := ⟨y 2 / x 2, by field_simp, div_pos (hy 2) (hx 2)⟩
  rw [hz2] at Ey2 Ey3 Ey4 Ey5 h2
  have hs2 : 0 < -1 * (z2 - 1) := by have := lt_of_mul_lt_mul_right (show z2 * x 2 < 1 * x 2 by linarith) (le_of_lt (hx 2)); linarith
  obtain ⟨z3, hz3, hzp3⟩ : ∃ z, y 3 = z * x 3 ∧ 0 < z := ⟨y 3 / x 3, by field_simp, div_pos (hy 3) (hx 3)⟩
  rw [hz3] at Ey2 Ey3 Ey4 Ey5 h3
  have hs3 : 0 < -1 * (z3 - 1) := by have := lt_of_mul_lt_mul_right (show z3 * x 3 < 1 * x 3 by linarith) (le_of_lt (hx 3)); linarith
  obtain ⟨z4, hz4, hzp4⟩ : ∃ z, y 4 = z * x 4 ∧ 0 < z := ⟨y 4 / x 4, by field_simp, div_pos (hy 4) (hx 4)⟩
  rw [hz4] at Ey2 Ey3 Ey4 Ey5 h4
  have hs4 : 0 < 1 * (z4 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 4 < z4 * x 4 by linarith) (le_of_lt (hx 4)); linarith
  obtain ⟨z5, hz5, hzp5⟩ : ∃ z, y 5 = z * x 5 ∧ 0 < z := ⟨y 5 / x 5, by field_simp, div_pos (hy 5) (hx 5)⟩
  rw [hz5] at Ey2 Ey3 Ey4 Ey5 h5
  have hs5 : 0 < 1 * (z5 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 5 < z5 * x 5 by linarith) (le_of_lt (hx 5)); linarith
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 2*x 3) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 4*x 5) : ℝ) := by have := hk 3; positivity
  have eN0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z0 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linear_combination this + (1 : ℝ) * eN0
  have hU0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2*z0 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z0) : ℝ) := by have := mul_pos (hu 0) hs0; linear_combination this + (1 : ℝ) * eU0
  have eN1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2*z1 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linear_combination this + (-1 : ℝ) * eN1
  have hU1 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2*z1 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z1) : ℝ) := by have := mul_pos (hu 1) hs1; linear_combination this + (-1 : ℝ) * eU1
  have eN2 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = d 2 * x 2 * (z2 - 1) := by linear_combination Ey2 - Ex2
  have eU2 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z2 - k 3*x 4*x 5*z2 + k 3*x 4*x 5*z4*z5) : ℝ) = u 2 * (z2 - 1) := by linear_combination Ey2 - z2 * Ex2
  have hN2 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 2) (hx 2)) hs2; linear_combination this + (1 : ℝ) * eN2
  have hU2 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z2 + k 3*x 4*x 5*z2 - k 3*x 4*x 5*z4*z5) : ℝ) := by have := mul_pos (hu 2) hs2; linear_combination this + (1 : ℝ) * eU2
  have eN3 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = d 3 * x 3 * (z3 - 1) := by linear_combination Ey3 - Ex3
  have eU3 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z3 - k 3*x 4*x 5*z3 + k 3*x 4*x 5*z4*z5) : ℝ) = u 3 * (z3 - 1) := by linear_combination Ey3 - z3 * Ex3
  have hN3 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 3) (hx 3)) hs3; linear_combination this + (1 : ℝ) * eN3
  have hU3 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z3 + k 3*x 4*x 5*z3 - k 3*x 4*x 5*z4*z5) : ℝ) := by have := mul_pos (hu 3) hs3; linear_combination this + (1 : ℝ) * eU3
  have eN4 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 4 * x 4 * (z4 - 1) := by linear_combination Ey4 - Ex4
  have eU4 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z4 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z4) : ℝ) = u 4 * (z4 - 1) := by linear_combination Ey4 - z4 * Ex4
  have hN4 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 4) (hx 4)) hs4; linear_combination this + (-1 : ℝ) * eN4
  have hU4 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z4 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z4) : ℝ) := by have := mul_pos (hu 4) hs4; linear_combination this + (-1 : ℝ) * eU4
  have eN5 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 5 * x 5 * (z5 - 1) := by linear_combination Ey5 - Ex5
  have eU5 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z5 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) = u 5 * (z5 - 1) := by linear_combination Ey5 - z5 * Ex5
  have hN5 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 5) (hx 5)) hs5; linear_combination this + (-1 : ℝ) * eN5
  have hU5 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z5 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) := by have := mul_pos (hu 5) hs5; linear_combination this + (-1 : ℝ) * eU5
  have t0 := (mul_pos (mul_pos hs2 hs3) hN2)
  have t1 := (mul_pos (mul_pos hzp3 hs3) hN2)
  have t2 := (mul_pos (mul_pos hzp2 hzp2) hU2)
  have t3 := (mul_pos (mul_pos hzp2 hs2) hU2)
  have t4 := (mul_pos (mul_pos hs2 hs2) hU2)
  have t5 := (mul_pos (mul_pos hzp3 hzp3) hU2)
  have t6 := (mul_pos (mul_pos hzp2 hs3) hU3)
  have t7 := (mul_pos (mul_pos hzp2 hs3) hkp2)
  have t8 := (mul_pos (mul_pos hs2 hs3) hkp2)
  have t9 := (mul_pos (mul_pos hzp3 hs3) hkp2)
  have t10 := (mul_pos hs5 hkp3)
  have t11 := (mul_pos (mul_pos hs2 hzp3) hkp3)
  have t12 := (mul_pos (mul_pos hs3 hs3) hkp3)
  have t13 := (mul_pos (mul_pos hs4 hzp5) hkp3)
  have key : (0:ℝ) < 0 := by linear_combination (1/8 : ℝ) * t0 + (1/8 : ℝ) * t1 + (1/8 : ℝ) * t2 + (1/4 : ℝ) * t3 + (1/8 : ℝ) * t4 + (1/8 : ℝ) * t5 + (1/8 : ℝ) * t6 + (1/8 : ℝ) * t7 + (1/8 : ℝ) * t8 + (1/8 : ℝ) * t9 + (1/4 : ℝ) * t10 + (1/4 : ℝ) * t11 + (1/8 : ℝ) * t12 + (1/4 : ℝ) * t13
  exact absurd key (lt_irrefl 0)

set_option maxHeartbeats 40000000 in
theorem case_368_cmpzmzp (k : Fin 4 → ℝ) (u d x y : Fin 6 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) (h2 : y 2 = x 2) (h3 : y 3 < x 3) (h4 : y 4 = x 4) (h5 : x 5 < y 5) : False := by
  have := hk 0; have := hx 0; have := hy 0; have := hx 1; have := hy 1; have := hx 2; have := hy 2; have := hx 3; have := hy 3; have := hx 4; have := hy 4; have := hx 5; have := hy 5
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex2 : u 2 - d 2 * x 2 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey2 : u 2 - d 2 * y 2 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex3 : u 3 - d 3 * x 3 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey3 : u 3 - d 3 * y 3 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex4 : u 4 - d 4 * x 4 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey4 : u 4 - d 4 * y 4 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex5 : u 5 - d 5 * x 5 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey5 : u 5 - d 5 * y 5 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  obtain ⟨z0, hz0, hzp0⟩ : ∃ z, y 0 = z * x 0 ∧ 0 < z := ⟨y 0 / x 0, by field_simp, div_pos (hy 0) (hx 0)⟩
  rw [hz0] at Ey0 Ey1 h0
  have hs0 : 0 < -1 * (z0 - 1) := by have := lt_of_mul_lt_mul_right (show z0 * x 0 < 1 * x 0 by linarith) (le_of_lt (hx 0)); linarith
  obtain ⟨z1, hz1, hzp1⟩ : ∃ z, y 1 = z * x 1 ∧ 0 < z := ⟨y 1 / x 1, by field_simp, div_pos (hy 1) (hx 1)⟩
  rw [hz1] at Ey0 Ey1 h1
  have hs1 : 0 < 1 * (z1 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 1 < z1 * x 1 by linarith) (le_of_lt (hx 1)); linarith
  rw [h2] at Ey2 Ey3 Ey4 Ey5
  obtain ⟨z3, hz3, hzp3⟩ : ∃ z, y 3 = z * x 3 ∧ 0 < z := ⟨y 3 / x 3, by field_simp, div_pos (hy 3) (hx 3)⟩
  rw [hz3] at Ey2 Ey3 Ey4 Ey5 h3
  have hs3 : 0 < -1 * (z3 - 1) := by have := lt_of_mul_lt_mul_right (show z3 * x 3 < 1 * x 3 by linarith) (le_of_lt (hx 3)); linarith
  rw [h4] at Ey2 Ey3 Ey4 Ey5
  obtain ⟨z5, hz5, hzp5⟩ : ∃ z, y 5 = z * x 5 ∧ 0 < z := ⟨y 5 / x 5, by field_simp, div_pos (hy 5) (hx 5)⟩
  rw [hz5] at Ey2 Ey3 Ey4 Ey5 h5
  have hs5 : 0 < 1 * (z5 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 5 < z5 * x 5 by linarith) (le_of_lt (hx 5)); linarith
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 2*x 3) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 4*x 5) : ℝ) := by have := hk 3; positivity
  have eN0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z0 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linear_combination this + (1 : ℝ) * eN0
  have hU0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2*z0 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z0) : ℝ) := by have := mul_pos (hu 0) hs0; linear_combination this + (1 : ℝ) * eU0
  have eN1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2*z1 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linear_combination this + (-1 : ℝ) * eN1
  have hU1 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2*z1 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z1) : ℝ) := by have := mul_pos (hu 1) hs1; linear_combination this + (-1 : ℝ) * eU1
  have zN2 : ((-k 2*x 2*x 3*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z5 - k 3*x 4*x 5) : ℝ) = 0 := by linear_combination Ey2 - Ex2
  have eN3 : ((-k 2*x 2*x 3*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z5 - k 3*x 4*x 5) : ℝ) = d 3 * x 3 * (z3 - 1) := by linear_combination Ey3 - Ex3
  have eU3 : ((-k 3*x 4*x 5*z3 + k 3*x 4*x 5*z5) : ℝ) = u 3 * (z3 - 1) := by linear_combination Ey3 - z3 * Ex3
  have hN3 : 0 < ((k 2*x 2*x 3*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 3) (hx 3)) hs3; linear_combination this + (1 : ℝ) * eN3
  have hU3 : 0 < ((k 3*x 4*x 5*z3 - k 3*x 4*x 5*z5) : ℝ) := by have := mul_pos (hu 3) hs3; linear_combination this + (1 : ℝ) * eU3
  have zN4 : ((k 2*x 2*x 3*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z5 + k 3*x 4*x 5) : ℝ) = 0 := by linear_combination Ey4 - Ex4
  have eN5 : ((k 2*x 2*x 3*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z5 + k 3*x 4*x 5) : ℝ) = d 5 * x 5 * (z5 - 1) := by linear_combination Ey5 - Ex5
  have eU5 : ((k 2*x 2*x 3*z3 - k 2*x 2*x 3*z5) : ℝ) = u 5 * (z5 - 1) := by linear_combination Ey5 - z5 * Ex5
  have hN5 : 0 < ((k 2*x 2*x 3*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 5) (hx 5)) hs5; linear_combination this + (-1 : ℝ) * eN5
  have hU5 : 0 < ((k 2*x 2*x 3*z3 - k 2*x 2*x 3*z5) : ℝ) := by have := mul_pos (hu 5) hs5; linear_combination this + (-1 : ℝ) * eU5
  have t0 := hN5
  have q0 := mul_eq_zero_of_right ((1) : ℝ) zN4
  have key : (0:ℝ) < 0 := by linear_combination (1 : ℝ) * t0 + (1 : ℝ) * q0
  exact absurd key (lt_irrefl 0)

set_option maxHeartbeats 40000000 in
theorem case_368_cmppmmp (k : Fin 4 → ℝ) (u d x y : Fin 6 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) (h2 : x 2 < y 2) (h3 : y 3 < x 3) (h4 : y 4 < x 4) (h5 : x 5 < y 5) : False := by
  have := hk 0; have := hx 0; have := hy 0; have := hx 1; have := hy 1; have := hx 2; have := hy 2; have := hx 3; have := hy 3; have := hx 4; have := hy 4; have := hx 5; have := hy 5
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex2 : u 2 - d 2 * x 2 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey2 : u 2 - d 2 * y 2 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex3 : u 3 - d 3 * x 3 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey3 : u 3 - d 3 * y 3 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex4 : u 4 - d 4 * x 4 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey4 : u 4 - d 4 * y 4 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex5 : u 5 - d 5 * x 5 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey5 : u 5 - d 5 * y 5 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  obtain ⟨z0, hz0, hzp0⟩ : ∃ z, y 0 = z * x 0 ∧ 0 < z := ⟨y 0 / x 0, by field_simp, div_pos (hy 0) (hx 0)⟩
  rw [hz0] at Ey0 Ey1 h0
  have hs0 : 0 < -1 * (z0 - 1) := by have := lt_of_mul_lt_mul_right (show z0 * x 0 < 1 * x 0 by linarith) (le_of_lt (hx 0)); linarith
  obtain ⟨z1, hz1, hzp1⟩ : ∃ z, y 1 = z * x 1 ∧ 0 < z := ⟨y 1 / x 1, by field_simp, div_pos (hy 1) (hx 1)⟩
  rw [hz1] at Ey0 Ey1 h1
  have hs1 : 0 < 1 * (z1 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 1 < z1 * x 1 by linarith) (le_of_lt (hx 1)); linarith
  obtain ⟨z2, hz2, hzp2⟩ : ∃ z, y 2 = z * x 2 ∧ 0 < z := ⟨y 2 / x 2, by field_simp, div_pos (hy 2) (hx 2)⟩
  rw [hz2] at Ey2 Ey3 Ey4 Ey5 h2
  have hs2 : 0 < 1 * (z2 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 2 < z2 * x 2 by linarith) (le_of_lt (hx 2)); linarith
  obtain ⟨z3, hz3, hzp3⟩ : ∃ z, y 3 = z * x 3 ∧ 0 < z := ⟨y 3 / x 3, by field_simp, div_pos (hy 3) (hx 3)⟩
  rw [hz3] at Ey2 Ey3 Ey4 Ey5 h3
  have hs3 : 0 < -1 * (z3 - 1) := by have := lt_of_mul_lt_mul_right (show z3 * x 3 < 1 * x 3 by linarith) (le_of_lt (hx 3)); linarith
  obtain ⟨z4, hz4, hzp4⟩ : ∃ z, y 4 = z * x 4 ∧ 0 < z := ⟨y 4 / x 4, by field_simp, div_pos (hy 4) (hx 4)⟩
  rw [hz4] at Ey2 Ey3 Ey4 Ey5 h4
  have hs4 : 0 < -1 * (z4 - 1) := by have := lt_of_mul_lt_mul_right (show z4 * x 4 < 1 * x 4 by linarith) (le_of_lt (hx 4)); linarith
  obtain ⟨z5, hz5, hzp5⟩ : ∃ z, y 5 = z * x 5 ∧ 0 < z := ⟨y 5 / x 5, by field_simp, div_pos (hy 5) (hx 5)⟩
  rw [hz5] at Ey2 Ey3 Ey4 Ey5 h5
  have hs5 : 0 < 1 * (z5 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 5 < z5 * x 5 by linarith) (le_of_lt (hx 5)); linarith
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 2*x 3) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 4*x 5) : ℝ) := by have := hk 3; positivity
  have eN0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z0 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linear_combination this + (1 : ℝ) * eN0
  have hU0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2*z0 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z0) : ℝ) := by have := mul_pos (hu 0) hs0; linear_combination this + (1 : ℝ) * eU0
  have eN1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2*z1 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linear_combination this + (-1 : ℝ) * eN1
  have hU1 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2*z1 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z1) : ℝ) := by have := mul_pos (hu 1) hs1; linear_combination this + (-1 : ℝ) * eU1
  have eN2 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = d 2 * x 2 * (z2 - 1) := by linear_combination Ey2 - Ex2
  have eU2 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z2 - k 3*x 4*x 5*z2 + k 3*x 4*x 5*z4*z5) : ℝ) = u 2 * (z2 - 1) := by linear_combination Ey2 - z2 * Ex2
  have hN2 : 0 < ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 2) (hx 2)) hs2; linear_combination this + (-1 : ℝ) * eN2
  have hU2 : 0 < ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z2 - k 3*x 4*x 5*z2 + k 3*x 4*x 5*z4*z5) : ℝ) := by have := mul_pos (hu 2) hs2; linear_combination this + (-1 : ℝ) * eU2
  have eN3 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = d 3 * x 3 * (z3 - 1) := by linear_combination Ey3 - Ex3
  have eU3 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z3 - k 3*x 4*x 5*z3 + k 3*x 4*x 5*z4*z5) : ℝ) = u 3 * (z3 - 1) := by linear_combination Ey3 - z3 * Ex3
  have hN3 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 3) (hx 3)) hs3; linear_combination this + (1 : ℝ) * eN3
  have hU3 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z3 + k 3*x 4*x 5*z3 - k 3*x 4*x 5*z4*z5) : ℝ) := by have := mul_pos (hu 3) hs3; linear_combination this + (1 : ℝ) * eU3
  have eN4 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 4 * x 4 * (z4 - 1) := by linear_combination Ey4 - Ex4
  have eU4 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z4 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z4) : ℝ) = u 4 * (z4 - 1) := by linear_combination Ey4 - z4 * Ex4
  have hN4 : 0 < ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 4) (hx 4)) hs4; linear_combination this + (1 : ℝ) * eN4
  have hU4 : 0 < ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z4 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5*z4) : ℝ) := by have := mul_pos (hu 4) hs4; linear_combination this + (1 : ℝ) * eU4
  have eN5 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 5 * x 5 * (z5 - 1) := by linear_combination Ey5 - Ex5
  have eU5 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z5 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) = u 5 * (z5 - 1) := by linear_combination Ey5 - z5 * Ex5
  have hN5 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 5) (hx 5)) hs5; linear_combination this + (-1 : ℝ) * eN5
  have hU5 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z5 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) := by have := mul_pos (hu 5) hs5; linear_combination this + (-1 : ℝ) * eU5
  have t0 := hN2
  have t1 := hN3
  have key : (0:ℝ) < 0 := by linear_combination (1/2 : ℝ) * t0 + (1/2 : ℝ) * t1
  exact absurd key (lt_irrefl 0)

set_option maxHeartbeats 40000000 in
theorem case_368_cmppppp (k : Fin 4 → ℝ) (u d x y : Fin 6 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) (h2 : x 2 < y 2) (h3 : x 3 < y 3) (h4 : x 4 < y 4) (h5 : x 5 < y 5) : False := by
  have := hk 0; have := hx 0; have := hy 0; have := hx 1; have := hy 1; have := hx 2; have := hy 2; have := hx 3; have := hy 3; have := hx 4; have := hy 4; have := hx 5; have := hy 5
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex2 : u 2 - d 2 * x 2 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey2 : u 2 - d 2 * y 2 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex3 : u 3 - d 3 * x 3 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey3 : u 3 - d 3 * y 3 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex4 : u 4 - d 4 * x 4 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey4 : u 4 - d 4 * y 4 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex5 : u 5 - d 5 * x 5 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey5 : u 5 - d 5 * y 5 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  obtain ⟨z0, hz0, hzp0⟩ : ∃ z, y 0 = z * x 0 ∧ 0 < z := ⟨y 0 / x 0, by field_simp, div_pos (hy 0) (hx 0)⟩
  rw [hz0] at Ey0 Ey1 h0
  have hs0 : 0 < -1 * (z0 - 1) := by have := lt_of_mul_lt_mul_right (show z0 * x 0 < 1 * x 0 by linarith) (le_of_lt (hx 0)); linarith
  obtain ⟨z1, hz1, hzp1⟩ : ∃ z, y 1 = z * x 1 ∧ 0 < z := ⟨y 1 / x 1, by field_simp, div_pos (hy 1) (hx 1)⟩
  rw [hz1] at Ey0 Ey1 h1
  have hs1 : 0 < 1 * (z1 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 1 < z1 * x 1 by linarith) (le_of_lt (hx 1)); linarith
  obtain ⟨z2, hz2, hzp2⟩ : ∃ z, y 2 = z * x 2 ∧ 0 < z := ⟨y 2 / x 2, by field_simp, div_pos (hy 2) (hx 2)⟩
  rw [hz2] at Ey2 Ey3 Ey4 Ey5 h2
  have hs2 : 0 < 1 * (z2 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 2 < z2 * x 2 by linarith) (le_of_lt (hx 2)); linarith
  obtain ⟨z3, hz3, hzp3⟩ : ∃ z, y 3 = z * x 3 ∧ 0 < z := ⟨y 3 / x 3, by field_simp, div_pos (hy 3) (hx 3)⟩
  rw [hz3] at Ey2 Ey3 Ey4 Ey5 h3
  have hs3 : 0 < 1 * (z3 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 3 < z3 * x 3 by linarith) (le_of_lt (hx 3)); linarith
  obtain ⟨z4, hz4, hzp4⟩ : ∃ z, y 4 = z * x 4 ∧ 0 < z := ⟨y 4 / x 4, by field_simp, div_pos (hy 4) (hx 4)⟩
  rw [hz4] at Ey2 Ey3 Ey4 Ey5 h4
  have hs4 : 0 < 1 * (z4 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 4 < z4 * x 4 by linarith) (le_of_lt (hx 4)); linarith
  obtain ⟨z5, hz5, hzp5⟩ : ∃ z, y 5 = z * x 5 ∧ 0 < z := ⟨y 5 / x 5, by field_simp, div_pos (hy 5) (hx 5)⟩
  rw [hz5] at Ey2 Ey3 Ey4 Ey5 h5
  have hs5 : 0 < 1 * (z5 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 5 < z5 * x 5 by linarith) (le_of_lt (hx 5)); linarith
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 2*x 3) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 4*x 5) : ℝ) := by have := hk 3; positivity
  have eN0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z0 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linear_combination this + (1 : ℝ) * eN0
  have hU0 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2*z0 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z0) : ℝ) := by have := mul_pos (hu 0) hs0; linear_combination this + (1 : ℝ) * eU0
  have eN1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2*z1 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linear_combination this + (-1 : ℝ) * eN1
  have hU1 : 0 < ((k 0*x 0^2*z0^2 - k 0*x 0^2*z1 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z1) : ℝ) := by have := mul_pos (hu 1) hs1; linear_combination this + (-1 : ℝ) * eU1
  have eN2 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = d 2 * x 2 * (z2 - 1) := by linear_combination Ey2 - Ex2
  have eU2 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z2 - k 3*x 4*x 5*z2 + k 3*x 4*x 5*z4*z5) : ℝ) = u 2 * (z2 - 1) := by linear_combination Ey2 - z2 * Ex2
  have hN2 : 0 < ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 2) (hx 2)) hs2; linear_combination this + (-1 : ℝ) * eN2
  have hU2 : 0 < ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z2 - k 3*x 4*x 5*z2 + k 3*x 4*x 5*z4*z5) : ℝ) := by have := mul_pos (hu 2) hs2; linear_combination this + (-1 : ℝ) * eU2
  have eN3 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = d 3 * x 3 * (z3 - 1) := by linear_combination Ey3 - Ex3
  have eU3 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z3 - k 3*x 4*x 5*z3 + k 3*x 4*x 5*z4*z5) : ℝ) = u 3 * (z3 - 1) := by linear_combination Ey3 - z3 * Ex3
  have hN3 : 0 < ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 3) (hx 3)) hs3; linear_combination this + (-1 : ℝ) * eN3
  have hU3 : 0 < ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z3 - k 3*x 4*x 5*z3 + k 3*x 4*x 5*z4*z5) : ℝ) := by have := mul_pos (hu 3) hs3; linear_combination this + (-1 : ℝ) * eU3
  have eN4 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 4 * x 4 * (z4 - 1) := by linear_combination Ey4 - Ex4
  have eU4 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z4 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z4) : ℝ) = u 4 * (z4 - 1) := by linear_combination Ey4 - z4 * Ex4
  have hN4 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 4) (hx 4)) hs4; linear_combination this + (-1 : ℝ) * eN4
  have hU4 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z4 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z4) : ℝ) := by have := mul_pos (hu 4) hs4; linear_combination this + (-1 : ℝ) * eU4
  have eN5 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 5 * x 5 * (z5 - 1) := by linear_combination Ey5 - Ex5
  have eU5 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z5 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) = u 5 * (z5 - 1) := by linear_combination Ey5 - z5 * Ex5
  have hN5 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 5) (hx 5)) hs5; linear_combination this + (-1 : ℝ) * eN5
  have hU5 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z5 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) := by have := mul_pos (hu 5) hs5; linear_combination this + (-1 : ℝ) * eU5
  have t0 := hN2
  have t1 := hN4
  have key : (0:ℝ) < 0 := by linear_combination (1/2 : ℝ) * t0 + (1/2 : ℝ) * t1
  exact absurd key (lt_irrefl 0)

set_option maxHeartbeats 40000000 in
theorem case_368_czmmpzp (k : Fin 4 → ℝ) (u d x y : Fin 6 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) (h2 : y 2 < x 2) (h3 : x 3 < y 3) (h4 : y 4 = x 4) (h5 : x 5 < y 5) : False := by
  have := hk 0; have := hx 0; have := hy 0; have := hx 1; have := hy 1; have := hx 2; have := hy 2; have := hx 3; have := hy 3; have := hx 4; have := hy 4; have := hx 5; have := hy 5
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex2 : u 2 - d 2 * x 2 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey2 : u 2 - d 2 * y 2 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex3 : u 3 - d 3 * x 3 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey3 : u 3 - d 3 * y 3 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex4 : u 4 - d 4 * x 4 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey4 : u 4 - d 4 * y 4 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex5 : u 5 - d 5 * x 5 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey5 : u 5 - d 5 * y 5 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1, hzp1⟩ : ∃ z, y 1 = z * x 1 ∧ 0 < z := ⟨y 1 / x 1, by field_simp, div_pos (hy 1) (hx 1)⟩
  rw [hz1] at Ey0 Ey1 h1
  have hs1 : 0 < -1 * (z1 - 1) := by have := lt_of_mul_lt_mul_right (show z1 * x 1 < 1 * x 1 by linarith) (le_of_lt (hx 1)); linarith
  obtain ⟨z2, hz2, hzp2⟩ : ∃ z, y 2 = z * x 2 ∧ 0 < z := ⟨y 2 / x 2, by field_simp, div_pos (hy 2) (hx 2)⟩
  rw [hz2] at Ey2 Ey3 Ey4 Ey5 h2
  have hs2 : 0 < -1 * (z2 - 1) := by have := lt_of_mul_lt_mul_right (show z2 * x 2 < 1 * x 2 by linarith) (le_of_lt (hx 2)); linarith
  obtain ⟨z3, hz3, hzp3⟩ : ∃ z, y 3 = z * x 3 ∧ 0 < z := ⟨y 3 / x 3, by field_simp, div_pos (hy 3) (hx 3)⟩
  rw [hz3] at Ey2 Ey3 Ey4 Ey5 h3
  have hs3 : 0 < 1 * (z3 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 3 < z3 * x 3 by linarith) (le_of_lt (hx 3)); linarith
  rw [h4] at Ey2 Ey3 Ey4 Ey5
  obtain ⟨z5, hz5, hzp5⟩ : ∃ z, y 5 = z * x 5 ∧ 0 < z := ⟨y 5 / x 5, by field_simp, div_pos (hy 5) (hx 5)⟩
  rw [hz5] at Ey2 Ey3 Ey4 Ey5 h5
  have hs5 : 0 < 1 * (z5 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 5 < z5 * x 5 by linarith) (le_of_lt (hx 5)); linarith
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 2*x 3) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 4*x 5) : ℝ) := by have := hk 3; positivity
  have zN0 : ((k 1*x 0*x 1*z1 - k 1*x 0*x 1) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-k 1*x 0*x 1*z1 + k 1*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 0*x 0^2*z1 + k 0*x 0^2) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < ((k 1*x 0*x 1*z1 - k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linear_combination this + (1 : ℝ) * eN1
  have hU1 : 0 < ((k 0*x 0^2*z1 - k 0*x 0^2) : ℝ) := by have := mul_pos (hu 1) hs1; linear_combination this + (1 : ℝ) * eU1
  have eN2 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z5 - k 3*x 4*x 5) : ℝ) = d 2 * x 2 * (z2 - 1) := by linear_combination Ey2 - Ex2
  have eU2 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z2 - k 3*x 4*x 5*z2 + k 3*x 4*x 5*z5) : ℝ) = u 2 * (z2 - 1) := by linear_combination Ey2 - z2 * Ex2
  have hN2 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 2) (hx 2)) hs2; linear_combination this + (1 : ℝ) * eN2
  have hU2 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z2 + k 3*x 4*x 5*z2 - k 3*x 4*x 5*z5) : ℝ) := by have := mul_pos (hu 2) hs2; linear_combination this + (1 : ℝ) * eU2
  have eN3 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z5 - k 3*x 4*x 5) : ℝ) = d 3 * x 3 * (z3 - 1) := by linear_combination Ey3 - Ex3
  have eU3 : ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z3 - k 3*x 4*x 5*z3 + k 3*x 4*x 5*z5) : ℝ) = u 3 * (z3 - 1) := by linear_combination Ey3 - z3 * Ex3
  have hN3 : 0 < ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z5 - k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 3) (hx 3)) hs3; linear_combination this + (-1 : ℝ) * eN3
  have hU3 : 0 < ((-k 2*x 2*x 3*z2*z3 + k 2*x 2*x 3*z3 - k 3*x 4*x 5*z3 + k 3*x 4*x 5*z5) : ℝ) := by have := mul_pos (hu 3) hs3; linear_combination this + (-1 : ℝ) * eU3
  have zN4 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z5 + k 3*x 4*x 5) : ℝ) = 0 := by linear_combination Ey4 - Ex4
  have eN5 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z5 + k 3*x 4*x 5) : ℝ) = d 5 * x 5 * (z5 - 1) := by linear_combination Ey5 - Ex5
  have eU5 : ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z5) : ℝ) = u 5 * (z5 - 1) := by linear_combination Ey5 - z5 * Ex5
  have hN5 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 5) (hx 5)) hs5; linear_combination this + (-1 : ℝ) * eN5
  have hU5 : 0 < ((k 2*x 2*x 3*z2*z3 - k 2*x 2*x 3*z5) : ℝ) := by have := mul_pos (hu 5) hs5; linear_combination this + (-1 : ℝ) * eU5
  have t0 := hN1
  have q0 := mul_eq_zero_of_right ((1) : ℝ) zN0
  have key : (0:ℝ) < 0 := by linear_combination (1 : ℝ) * t0 + (1 : ℝ) * q0
  exact absurd key (lt_irrefl 0)

set_option maxHeartbeats 40000000 in
theorem case_368_czmzpmp (k : Fin 4 → ℝ) (u d x y : Fin 6 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) (h2 : y 2 = x 2) (h3 : x 3 < y 3) (h4 : y 4 < x 4) (h5 : x 5 < y 5) : False := by
  have := hk 0; have := hx 0; have := hy 0; have := hx 1; have := hy 1; have := hx 2; have := hy 2; have := hx 3; have := hy 3; have := hx 4; have := hy 4; have := hx 5; have := hy 5
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex2 : u 2 - d 2 * x 2 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey2 : u 2 - d 2 * y 2 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex3 : u 3 - d 3 * x 3 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey3 : u 3 - d 3 * y 3 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex4 : u 4 - d 4 * x 4 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey4 : u 4 - d 4 * y 4 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex5 : u 5 - d 5 * x 5 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey5 : u 5 - d 5 * y 5 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1, hzp1⟩ : ∃ z, y 1 = z * x 1 ∧ 0 < z := ⟨y 1 / x 1, by field_simp, div_pos (hy 1) (hx 1)⟩
  rw [hz1] at Ey0 Ey1 h1
  have hs1 : 0 < -1 * (z1 - 1) := by have := lt_of_mul_lt_mul_right (show z1 * x 1 < 1 * x 1 by linarith) (le_of_lt (hx 1)); linarith
  rw [h2] at Ey2 Ey3 Ey4 Ey5
  obtain ⟨z3, hz3, hzp3⟩ : ∃ z, y 3 = z * x 3 ∧ 0 < z := ⟨y 3 / x 3, by field_simp, div_pos (hy 3) (hx 3)⟩
  rw [hz3] at Ey2 Ey3 Ey4 Ey5 h3
  have hs3 : 0 < 1 * (z3 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 3 < z3 * x 3 by linarith) (le_of_lt (hx 3)); linarith
  obtain ⟨z4, hz4, hzp4⟩ : ∃ z, y 4 = z * x 4 ∧ 0 < z := ⟨y 4 / x 4, by field_simp, div_pos (hy 4) (hx 4)⟩
  rw [hz4] at Ey2 Ey3 Ey4 Ey5 h4
  have hs4 : 0 < -1 * (z4 - 1) := by have := lt_of_mul_lt_mul_right (show z4 * x 4 < 1 * x 4 by linarith) (le_of_lt (hx 4)); linarith
  obtain ⟨z5, hz5, hzp5⟩ : ∃ z, y 5 = z * x 5 ∧ 0 < z := ⟨y 5 / x 5, by field_simp, div_pos (hy 5) (hx 5)⟩
  rw [hz5] at Ey2 Ey3 Ey4 Ey5 h5
  have hs5 : 0 < 1 * (z5 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 5 < z5 * x 5 by linarith) (le_of_lt (hx 5)); linarith
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 2*x 3) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 4*x 5) : ℝ) := by have := hk 3; positivity
  have zN0 : ((k 1*x 0*x 1*z1 - k 1*x 0*x 1) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-k 1*x 0*x 1*z1 + k 1*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 0*x 0^2*z1 + k 0*x 0^2) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < ((k 1*x 0*x 1*z1 - k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linear_combination this + (1 : ℝ) * eN1
  have hU1 : 0 < ((k 0*x 0^2*z1 - k 0*x 0^2) : ℝ) := by have := mul_pos (hu 1) hs1; linear_combination this + (1 : ℝ) * eU1
  have zN2 : ((-k 2*x 2*x 3*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = 0 := by linear_combination Ey2 - Ex2
  have eN3 : ((-k 2*x 2*x 3*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = d 3 * x 3 * (z3 - 1) := by linear_combination Ey3 - Ex3
  have eU3 : ((-k 3*x 4*x 5*z3 + k 3*x 4*x 5*z4*z5) : ℝ) = u 3 * (z3 - 1) := by linear_combination Ey3 - z3 * Ex3
  have hN3 : 0 < ((-k 2*x 2*x 3*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 3) (hx 3)) hs3; linear_combination this + (-1 : ℝ) * eN3
  have hU3 : 0 < ((-k 3*x 4*x 5*z3 + k 3*x 4*x 5*z4*z5) : ℝ) := by have := mul_pos (hu 3) hs3; linear_combination this + (-1 : ℝ) * eU3
  have eN4 : ((k 2*x 2*x 3*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 4 * x 4 * (z4 - 1) := by linear_combination Ey4 - Ex4
  have eU4 : ((k 2*x 2*x 3*z3 - k 2*x 2*x 3*z4 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z4) : ℝ) = u 4 * (z4 - 1) := by linear_combination Ey4 - z4 * Ex4
  have hN4 : 0 < ((-k 2*x 2*x 3*z3 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 4) (hx 4)) hs4; linear_combination this + (1 : ℝ) * eN4
  have hU4 : 0 < ((-k 2*x 2*x 3*z3 + k 2*x 2*x 3*z4 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5*z4) : ℝ) := by have := mul_pos (hu 4) hs4; linear_combination this + (1 : ℝ) * eU4
  have eN5 : ((k 2*x 2*x 3*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 5 * x 5 * (z5 - 1) := by linear_combination Ey5 - Ex5
  have eU5 : ((k 2*x 2*x 3*z3 - k 2*x 2*x 3*z5 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) = u 5 * (z5 - 1) := by linear_combination Ey5 - z5 * Ex5
  have hN5 : 0 < ((k 2*x 2*x 3*z3 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 5) (hx 5)) hs5; linear_combination this + (-1 : ℝ) * eN5
  have hU5 : 0 < ((k 2*x 2*x 3*z3 - k 2*x 2*x 3*z5 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) := by have := mul_pos (hu 5) hs5; linear_combination this + (-1 : ℝ) * eU5
  have t0 := hN1
  have q0 := mul_eq_zero_of_right ((1) : ℝ) zN0
  have key : (0:ℝ) < 0 := by linear_combination (1 : ℝ) * t0 + (1 : ℝ) * q0
  exact absurd key (lt_irrefl 0)

set_option maxHeartbeats 40000000 in
theorem case_368_czmpzpp (k : Fin 4 → ℝ) (u d x y : Fin 6 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) (h2 : x 2 < y 2) (h3 : y 3 = x 3) (h4 : x 4 < y 4) (h5 : x 5 < y 5) : False := by
  have := hk 0; have := hx 0; have := hy 0; have := hx 1; have := hy 1; have := hx 2; have := hy 2; have := hx 3; have := hy 3; have := hx 4; have := hy 4; have := hx 5; have := hy 5
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex2 : u 2 - d 2 * x 2 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey2 : u 2 - d 2 * y 2 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex3 : u 3 - d 3 * x 3 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey3 : u 3 - d 3 * y 3 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex4 : u 4 - d 4 * x 4 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey4 : u 4 - d 4 * y 4 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex5 : u 5 - d 5 * x 5 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey5 : u 5 - d 5 * y 5 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1, hzp1⟩ : ∃ z, y 1 = z * x 1 ∧ 0 < z := ⟨y 1 / x 1, by field_simp, div_pos (hy 1) (hx 1)⟩
  rw [hz1] at Ey0 Ey1 h1
  have hs1 : 0 < -1 * (z1 - 1) := by have := lt_of_mul_lt_mul_right (show z1 * x 1 < 1 * x 1 by linarith) (le_of_lt (hx 1)); linarith
  obtain ⟨z2, hz2, hzp2⟩ : ∃ z, y 2 = z * x 2 ∧ 0 < z := ⟨y 2 / x 2, by field_simp, div_pos (hy 2) (hx 2)⟩
  rw [hz2] at Ey2 Ey3 Ey4 Ey5 h2
  have hs2 : 0 < 1 * (z2 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 2 < z2 * x 2 by linarith) (le_of_lt (hx 2)); linarith
  rw [h3] at Ey2 Ey3 Ey4 Ey5
  obtain ⟨z4, hz4, hzp4⟩ : ∃ z, y 4 = z * x 4 ∧ 0 < z := ⟨y 4 / x 4, by field_simp, div_pos (hy 4) (hx 4)⟩
  rw [hz4] at Ey2 Ey3 Ey4 Ey5 h4
  have hs4 : 0 < 1 * (z4 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 4 < z4 * x 4 by linarith) (le_of_lt (hx 4)); linarith
  obtain ⟨z5, hz5, hzp5⟩ : ∃ z, y 5 = z * x 5 ∧ 0 < z := ⟨y 5 / x 5, by field_simp, div_pos (hy 5) (hx 5)⟩
  rw [hz5] at Ey2 Ey3 Ey4 Ey5 h5
  have hs5 : 0 < 1 * (z5 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 5 < z5 * x 5 by linarith) (le_of_lt (hx 5)); linarith
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 2*x 3) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 4*x 5) : ℝ) := by have := hk 3; positivity
  have zN0 : ((k 1*x 0*x 1*z1 - k 1*x 0*x 1) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-k 1*x 0*x 1*z1 + k 1*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 0*x 0^2*z1 + k 0*x 0^2) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < ((k 1*x 0*x 1*z1 - k 1*x 0*x 1) : ℝ) := by have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linear_combination this + (1 : ℝ) * eN1
  have hU1 : 0 < ((k 0*x 0^2*z1 - k 0*x 0^2) : ℝ) := by have := mul_pos (hu 1) hs1; linear_combination this + (1 : ℝ) * eU1
  have eN2 : ((-k 2*x 2*x 3*z2 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = d 2 * x 2 * (z2 - 1) := by linear_combination Ey2 - Ex2
  have eU2 : ((-k 3*x 4*x 5*z2 + k 3*x 4*x 5*z4*z5) : ℝ) = u 2 * (z2 - 1) := by linear_combination Ey2 - z2 * Ex2
  have hN2 : 0 < ((-k 2*x 2*x 3*z2 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 2) (hx 2)) hs2; linear_combination this + (-1 : ℝ) * eN2
  have hU2 : 0 < ((-k 3*x 4*x 5*z2 + k 3*x 4*x 5*z4*z5) : ℝ) := by have := mul_pos (hu 2) hs2; linear_combination this + (-1 : ℝ) * eU2
  have zN3 : ((-k 2*x 2*x 3*z2 + k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = 0 := by linear_combination Ey3 - Ex3
  have eN4 : ((k 2*x 2*x 3*z2 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 4 * x 4 * (z4 - 1) := by linear_combination Ey4 - Ex4
  have eU4 : ((k 2*x 2*x 3*z2 - k 2*x 2*x 3*z4 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z4) : ℝ) = u 4 * (z4 - 1) := by linear_combination Ey4 - z4 * Ex4
  have hN4 : 0 < ((k 2*x 2*x 3*z2 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 4) (hx 4)) hs4; linear_combination this + (-1 : ℝ) * eN4
  have hU4 : 0 < ((k 2*x 2*x 3*z2 - k 2*x 2*x 3*z4 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z4) : ℝ) := by have := mul_pos (hu 4) hs4; linear_combination this + (-1 : ℝ) * eU4
  have eN5 : ((k 2*x 2*x 3*z2 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 5 * x 5 * (z5 - 1) := by linear_combination Ey5 - Ex5
  have eU5 : ((k 2*x 2*x 3*z2 - k 2*x 2*x 3*z5 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) = u 5 * (z5 - 1) := by linear_combination Ey5 - z5 * Ex5
  have hN5 : 0 < ((k 2*x 2*x 3*z2 - k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 5) (hx 5)) hs5; linear_combination this + (-1 : ℝ) * eN5
  have hU5 : 0 < ((k 2*x 2*x 3*z2 - k 2*x 2*x 3*z5 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) := by have := mul_pos (hu 5) hs5; linear_combination this + (-1 : ℝ) * eU5
  have t0 := hN1
  have q0 := mul_eq_zero_of_right ((1) : ℝ) zN0
  have key : (0:ℝ) < 0 := by linear_combination (1 : ℝ) * t0 + (1 : ℝ) * q0
  exact absurd key (lt_irrefl 0)

set_option maxHeartbeats 40000000 in
theorem case_368_czzmzzp (k : Fin 4 → ℝ) (u d x y : Fin 6 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 = x 1) (h2 : y 2 < x 2) (h3 : y 3 = x 3) (h4 : y 4 = x 4) (h5 : x 5 < y 5) : False := by
  have := hk 0; have := hx 0; have := hy 0; have := hx 1; have := hy 1; have := hx 2; have := hy 2; have := hx 3; have := hy 3; have := hx 4; have := hy 4; have := hx 5; have := hy 5
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex2 : u 2 - d 2 * x 2 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey2 : u 2 - d 2 * y 2 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex3 : u 3 - d 3 * x 3 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey3 : u 3 - d 3 * y 3 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex4 : u 4 - d 4 * x 4 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey4 : u 4 - d 4 * y 4 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex5 : u 5 - d 5 * x 5 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey5 : u 5 - d 5 * y 5 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  rw [h0] at Ey0 Ey1
  rw [h1] at Ey0 Ey1
  obtain ⟨z2, hz2, hzp2⟩ : ∃ z, y 2 = z * x 2 ∧ 0 < z := ⟨y 2 / x 2, by field_simp, div_pos (hy 2) (hx 2)⟩
  rw [hz2] at Ey2 Ey3 Ey4 Ey5 h2
  have hs2 : 0 < -1 * (z2 - 1) := by have := lt_of_mul_lt_mul_right (show z2 * x 2 < 1 * x 2 by linarith) (le_of_lt (hx 2)); linarith
  rw [h3] at Ey2 Ey3 Ey4 Ey5
  rw [h4] at Ey2 Ey3 Ey4 Ey5
  obtain ⟨z5, hz5, hzp5⟩ : ∃ z, y 5 = z * x 5 ∧ 0 < z := ⟨y 5 / x 5, by field_simp, div_pos (hy 5) (hx 5)⟩
  rw [hz5] at Ey2 Ey3 Ey4 Ey5 h5
  have hs5 : 0 < 1 * (z5 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 5 < z5 * x 5 by linarith) (le_of_lt (hx 5)); linarith
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 2*x 3) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 4*x 5) : ℝ) := by have := hk 3; positivity
  have zN0 : ((0) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have zN1 : ((0) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have eN2 : ((-k 2*x 2*x 3*z2 + k 2*x 2*x 3 + k 3*x 4*x 5*z5 - k 3*x 4*x 5) : ℝ) = d 2 * x 2 * (z2 - 1) := by linear_combination Ey2 - Ex2
  have eU2 : ((-k 3*x 4*x 5*z2 + k 3*x 4*x 5*z5) : ℝ) = u 2 * (z2 - 1) := by linear_combination Ey2 - z2 * Ex2
  have hN2 : 0 < ((k 2*x 2*x 3*z2 - k 2*x 2*x 3 - k 3*x 4*x 5*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 2) (hx 2)) hs2; linear_combination this + (1 : ℝ) * eN2
  have hU2 : 0 < ((k 3*x 4*x 5*z2 - k 3*x 4*x 5*z5) : ℝ) := by have := mul_pos (hu 2) hs2; linear_combination this + (1 : ℝ) * eU2
  have zN3 : ((-k 2*x 2*x 3*z2 + k 2*x 2*x 3 + k 3*x 4*x 5*z5 - k 3*x 4*x 5) : ℝ) = 0 := by linear_combination Ey3 - Ex3
  have zN4 : ((k 2*x 2*x 3*z2 - k 2*x 2*x 3 - k 3*x 4*x 5*z5 + k 3*x 4*x 5) : ℝ) = 0 := by linear_combination Ey4 - Ex4
  have eN5 : ((k 2*x 2*x 3*z2 - k 2*x 2*x 3 - k 3*x 4*x 5*z5 + k 3*x 4*x 5) : ℝ) = d 5 * x 5 * (z5 - 1) := by linear_combination Ey5 - Ex5
  have eU5 : ((k 2*x 2*x 3*z2 - k 2*x 2*x 3*z5) : ℝ) = u 5 * (z5 - 1) := by linear_combination Ey5 - z5 * Ex5
  have hN5 : 0 < ((k 2*x 2*x 3*z2 - k 2*x 2*x 3 - k 3*x 4*x 5*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 5) (hx 5)) hs5; linear_combination this + (-1 : ℝ) * eN5
  have hU5 : 0 < ((k 2*x 2*x 3*z2 - k 2*x 2*x 3*z5) : ℝ) := by have := mul_pos (hu 5) hs5; linear_combination this + (-1 : ℝ) * eU5
  have t0 := hN5
  have q0 := mul_eq_zero_of_right ((1) : ℝ) zN4
  have key : (0:ℝ) < 0 := by linear_combination (1 : ℝ) * t0 + (1 : ℝ) * q0
  exact absurd key (lt_irrefl 0)

set_option maxHeartbeats 40000000 in
theorem case_368_czzzzmp (k : Fin 4 → ℝ) (u d x y : Fin 6 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 6 → ℕ) ![![1, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 = x 1) (h2 : y 2 = x 2) (h3 : y 3 = x 3) (h4 : y 4 < x 4) (h5 : x 5 < y 5) : False := by
  have := hk 0; have := hx 0; have := hy 0; have := hx 1; have := hy 1; have := hx 2; have := hy 2; have := hx 3; have := hy 3; have := hx 4; have := hy 4; have := hx 5; have := hy 5
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 0 * x 5 ^ 0 = 0 := by have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 0 * y 5 ^ 0 = 0 := by have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex2 : u 2 - d 2 * x 2 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey2 : u 2 - d 2 * y 2 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex3 : u 3 - d 3 * x 3 + (-1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey3 : u 3 - d 3 * y 3 + (-1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 3; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex4 : u 4 - d 4 * x 4 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey4 : u 4 - d 4 * y 4 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 4; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex5 : u 5 - d 5 * x 5 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 * x 3 ^ 1 * x 4 ^ 0 * x 5 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 0 * x 3 ^ 0 * x 4 ^ 1 * x 5 ^ 1 = 0 := by have h := hfx 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey5 : u 5 - d 5 * y 5 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 * y 3 ^ 1 * y 4 ^ 0 * y 5 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 0 * y 3 ^ 0 * y 4 ^ 1 * y 5 ^ 1 = 0 := by have h := hfy 5; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  rw [h0] at Ey0 Ey1
  rw [h1] at Ey0 Ey1
  rw [h2] at Ey2 Ey3 Ey4 Ey5
  rw [h3] at Ey2 Ey3 Ey4 Ey5
  obtain ⟨z4, hz4, hzp4⟩ : ∃ z, y 4 = z * x 4 ∧ 0 < z := ⟨y 4 / x 4, by field_simp, div_pos (hy 4) (hx 4)⟩
  rw [hz4] at Ey2 Ey3 Ey4 Ey5 h4
  have hs4 : 0 < -1 * (z4 - 1) := by have := lt_of_mul_lt_mul_right (show z4 * x 4 < 1 * x 4 by linarith) (le_of_lt (hx 4)); linarith
  obtain ⟨z5, hz5, hzp5⟩ : ∃ z, y 5 = z * x 5 ∧ 0 < z := ⟨y 5 / x 5, by field_simp, div_pos (hy 5) (hx 5)⟩
  rw [hz5] at Ey2 Ey3 Ey4 Ey5 h5
  have hs5 : 0 < 1 * (z5 - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x 5 < z5 * x 5 by linarith) (le_of_lt (hx 5)); linarith
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 2*x 3) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 4*x 5) : ℝ) := by have := hk 3; positivity
  have zN0 : ((0) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have zN1 : ((0) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have zN2 : ((k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = 0 := by linear_combination Ey2 - Ex2
  have zN3 : ((k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) = 0 := by linear_combination Ey3 - Ex3
  have eN4 : ((-k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 4 * x 4 * (z4 - 1) := by linear_combination Ey4 - Ex4
  have eU4 : ((-k 2*x 2*x 3*z4 + k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z4) : ℝ) = u 4 * (z4 - 1) := by linear_combination Ey4 - z4 * Ex4
  have hN4 : 0 < ((k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 4) (hx 4)) hs4; linear_combination this + (1 : ℝ) * eN4
  have hU4 : 0 < ((k 2*x 2*x 3*z4 - k 2*x 2*x 3 + k 3*x 4*x 5*z4*z5 - k 3*x 4*x 5*z4) : ℝ) := by have := mul_pos (hu 4) hs4; linear_combination this + (1 : ℝ) * eU4
  have eN5 : ((-k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) = d 5 * x 5 * (z5 - 1) := by linear_combination Ey5 - Ex5
  have eU5 : ((-k 2*x 2*x 3*z5 + k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) = u 5 * (z5 - 1) := by linear_combination Ey5 - z5 * Ex5
  have hN5 : 0 < ((-k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5) : ℝ) := by have := mul_pos (mul_pos (hd 5) (hx 5)) hs5; linear_combination this + (-1 : ℝ) * eN5
  have hU5 : 0 < ((-k 2*x 2*x 3*z5 + k 2*x 2*x 3 - k 3*x 4*x 5*z4*z5 + k 3*x 4*x 5*z5) : ℝ) := by have := mul_pos (hu 5) hs5; linear_combination this + (-1 : ℝ) * eU5
  have t0 := hN5
  have q0 := mul_eq_zero_of_right ((1) : ℝ) zN2
  have key : (0:ℝ) < 0 := by linear_combination (1 : ℝ) * t0 + (-1 : ℝ) * q0
  exact absurd key (lt_irrefl 0)

end CSTR.Big368
