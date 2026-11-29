import CSTR.Injective

/-!
# At most one positive steady state: two-species three-reaction networks

Certificates of infeasibility found by linear programming and checked here by the kernel
(scripts/lean_certs2.py). No SMT solver is trusted.
-/

namespace CSTR.Cert2_4

open CSTR.Inj
set_option maxHeartbeats 20000000 in
theorem case_43_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 + k 3*x 1^2*z1^2 - k 3*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1^2*z0 + k 3*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 + k 3*x 1^2*z1^2 - k 3*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1^2*z0 + k 3*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((2*k 2*x 0*z0 - 2*k 2*x 0 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((2*k 2*x 0*z0 - 2*k 2*x 0*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((2*k 2*x 0*z0 - 2*k 2*x 0 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((2*k 2*x 0*z0 - 2*k 2*x 0*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((z0 - z1^2) : ℝ) 0 with hg2 | hg2 | hg2
  · have hgs2 : 0 < -1 * ((z0 - z1^2) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
    have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
    have t3 := (mul_pos (mul_pos hzp0 hzp0) hP2b)
    have t4 := (mul_pos (mul_pos hzp0 hs0) hP2b)
    have t5 := (mul_pos (mul_pos hs0 hs0) hP2b)
    have t6 := (mul_pos hs0 hkp0)
    have t7 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7]
  · have t0 := (mul_pos (mul_pos hzp0 hzp0) hN0)
    have t1 := (mul_pos (mul_pos hzp0 hs0) hN0)
    have t2 := (mul_pos (mul_pos hzp1 hs1) hN0)
    have t3 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t4 := (mul_pos (mul_pos hs0 hs0) hU0)
    have t5 := (mul_pos (mul_pos hs1 hs1) hU0)
    have t6 := (mul_pos hzp1 hU1)
    have t7 := (mul_pos (mul_pos hzp0 hs0) hU1)
    have t8 := (mul_pos (mul_pos hs0 hs0) hU1)
    have t9 := (mul_pos (mul_pos hs1 hs1) hU1)
    have t10 := (mul_pos (mul_pos hs0 hs1) hkp0)
    have t11 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    have t12 := (mul_pos (mul_pos hs0 hzp1) hkp1)
    have t13 := (mul_pos (mul_pos hs0 hzp1) hkp5)
    have t14 := mul_eq_zero_of_right ((k 0) : ℝ) hg2
    have t15 := mul_eq_zero_of_right ((k 1*x 0^2) : ℝ) hg2
    have t16 := mul_eq_zero_of_right ((k 2*x 0 - k 3*x 1^2) : ℝ) hg2
    have t17 := mul_eq_zero_of_right ((k 0*z0) : ℝ) hg2
    have t18 := mul_eq_zero_of_right ((k 1*x 0^2*z0) : ℝ) hg2
    have t19 := mul_eq_zero_of_right ((k 2*x 0*z0 - k 3*x 1^2*z0) : ℝ) hg2
    have t20 := mul_eq_zero_of_right ((k 5*x 1^2*z1) : ℝ) hg2
    have t21 := mul_eq_zero_of_right ((k 2*x 0*z1 - k 3*x 1^2*z1) : ℝ) hg2
    have t22 := mul_eq_zero_of_right ((k 1*x 0^2*z0^2) : ℝ) hg2
    have t23 := mul_eq_zero_of_right ((k 5*x 1^2*z1^2) : ℝ) hg2
    have t24 := mul_eq_zero_of_right ((k 2*x 0*z1^2 - k 3*x 1^2*z1^2) : ℝ) hg2
    have c0_2 := mul_eq_zero_of_right ((k 2*x 0*z0^2) : ℝ) hg2
    have c1_2 := mul_eq_zero_of_right ((-k 2*x 0*z0^2 + k 2*x 0*z0) : ℝ) hg2
    have c2_2 := mul_eq_zero_of_right ((-k 2*x 0*z1^2 + k 2*x 0*z1) : ℝ) hg2
    have c3_2 := mul_eq_zero_of_right ((-k 2*x 0*z0^2 + k 2*x 0*z0) : ℝ) hg2
    have c4_2 := mul_eq_zero_of_right ((k 2*x 0*z0^2 - 2*k 2*x 0*z0 + k 2*x 0) : ℝ) hg2
    have c5_2 := mul_eq_zero_of_right ((k 2*x 0*z1^2 - 2*k 2*x 0*z1 + k 2*x 0) : ℝ) hg2
    have c6_2 := mul_eq_zero_of_right ((k 2*x 0*z1) : ℝ) hg2
    have c7_2 := mul_eq_zero_of_right ((-k 2*x 0*z0^2 + k 2*x 0*z0) : ℝ) hg2
    have c8_2 := mul_eq_zero_of_right ((k 2*x 0*z0^2 - 2*k 2*x 0*z0 + k 2*x 0) : ℝ) hg2
    have c9_2 := mul_eq_zero_of_right ((k 2*x 0*z1^2 - 2*k 2*x 0*z1 + k 2*x 0) : ℝ) hg2
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, c0_2, c1_2, c2_2, c3_2, c4_2, c5_2, c6_2, c7_2, c8_2, c9_2]
  · have hgs2 : 0 < 1 * ((z0 - z1^2) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos hzp1 hN0)
    have t1 := (mul_pos hs0 hU1)
    have t2 := (mul_pos hgs2 hU1)
    have t3 := (mul_pos (mul_pos hzp1 hgs2) hU1)
    have t4 := (mul_pos (mul_pos (mul_pos hzp0 hzp1) hzp1) hU1)
    have t5 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hU1)
    have t6 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hU1)
    have t7 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hzp1) hU1)
    have t8 := (mul_pos (mul_pos hgs2 hgs2) hP2a)
    have t9 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hP2a)
    have t10 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hP2a)
    have t11 := (mul_pos (mul_pos (mul_pos hzp0 hzp1) hzp1) hP2a)
    have t12 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hP2a)
    have t13 := (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hP2a)
    have t14 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hP2a)
    have t15 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hP2a)
    have t16 := (mul_pos (mul_pos (mul_pos hs1 hs1) hgs2) hP2a)
    have t17 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hP2b)
    have t18 := (mul_pos (mul_pos (mul_pos hzp0 hzp1) hgs2) hP2b)
    have t19 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hP2b)
    have t20 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs2) hP2b)
    have t21 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hP2b)
    have t22 := (mul_pos (mul_pos hs0 hzp1) hkp1)
    have t23 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hkp1)
    have t24 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hkp5)
    have t25 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hkp5)
    have t26 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hgs2) hkp5)
    have t27 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hkp5)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27]

set_option maxHeartbeats 20000000 in
theorem case_43_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1^2*z0 + k 3*x 1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1^2*z0 + k 3*x 1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((2*k 2*x 0*z0 - 2*k 2*x 0) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t1 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp0)
  have t5 := (mul_pos hs0 hkp1)
  have t6 := (mul_pos (mul_pos hzp0 hs0) hkp3)
  have t7 := mul_eq_zero_of_right ((1) : ℝ) zN1
  have t8 := mul_eq_zero_of_right ((z0) : ℝ) zN1
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8]

set_option maxHeartbeats 20000000 in
theorem case_43_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < 1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 + k 3*x 1^2*z1^2 - k 3*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1^2*z0 + k 3*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 + k 3*x 1^2*z1^2 - k 3*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1^2*z0 + k 3*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((2*k 2*x 0*z0 - 2*k 2*x 0 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((2*k 2*x 0*z0 - 2*k 2*x 0*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((2*k 2*x 0*z0 - 2*k 2*x 0 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((2*k 2*x 0*z0 - 2*k 2*x 0*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos hs0 hkp0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp3)
  have t6 := (mul_pos (mul_pos hzp0 hs1) hkp3)
  have t7 := (mul_pos (mul_pos hs0 hs0) hkp3)
  have t8 := (mul_pos (mul_pos hs0 hs1) hkp3)
  have t9 := (mul_pos (mul_pos hs1 hs1) hkp3)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]

set_option maxHeartbeats 20000000 in
theorem case_43_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have zN0 : ((k 3*x 1^2*z1^2 - k 3*x 1^2) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-2*k 2*x 0*z1 + 2*k 2*x 0 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-2*k 2*x 0*z1 + 2*k 2*x 0 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp1 hzp1) hU1)
  have t1 := (mul_pos (mul_pos hzp1 hs1) hU1)
  have t2 := (mul_pos (mul_pos hs1 hs1) hU1)
  have t3 := (mul_pos hs1 hkp2)
  have t4 := (mul_pos (mul_pos hzp1 hs1) hkp3)
  have t5 := (mul_pos (mul_pos hzp1 hs1) hkp5)
  linarith [t0, t1, t2, t3, t4, t5]

theorem atmostone_43 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 2], ![0, 1]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_43_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_43_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_43_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_43_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_43_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_43_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_43_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_43_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_52_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 1], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 1], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0*x 1) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1 + k 3*x 1*z1 - k 3*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1*z0 - k 3*x 1*z0 + k 3*x 1*z1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1 + k 3*x 1*z1 - k 3*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1*z0 - k 3*x 1*z0 + k 3*x 1*z1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp1 hzp1) hU1)
  have t1 := (mul_pos (mul_pos hzp1 hs1) hU1)
  have t2 := (mul_pos (mul_pos hs1 hs1) hU1)
  have t3 := (mul_pos (mul_pos hzp1 hs1) hkp5)
  linarith [t0, t1, t2, t3]

set_option maxHeartbeats 20000000 in
theorem case_52_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 1], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 1], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0*x 1) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*x 1*z0 + k 2*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1*z0 + k 3*x 1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*x 1*z0 + k 2*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1*z0 + k 3*x 1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((0) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t1 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp0)
  have t5 := (mul_pos hs0 hkp1)
  have t6 := (mul_pos (mul_pos hs0 hs0) hkp2)
  have t7 := (mul_pos (mul_pos hzp0 hs0) hkp3)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7]

set_option maxHeartbeats 20000000 in
theorem case_52_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 1], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 1], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < 1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0*x 1) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1 + k 3*x 1*z1 - k 3*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1*z0 - k 3*x 1*z0 + k 3*x 1*z1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1 + k 3*x 1*z1 - k 3*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1*z0 - k 3*x 1*z0 + k 3*x 1*z1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((-k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU1)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU1)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU1)
  have t3 := (mul_pos (mul_pos hzp0 hs1) hkp5)
  have t4 := (mul_pos (mul_pos hs0 hs1) hkp5)
  have t5 := (mul_pos (mul_pos hs1 hs1) hkp5)
  linarith [t0, t1, t2, t3, t4, t5]

set_option maxHeartbeats 20000000 in
theorem case_52_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 1], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 1], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0*x 1) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have zN0 : ((-k 2*x 0*x 1*z1 + k 2*x 0*x 1 + k 3*x 1*z1 - k 3*x 1) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp1 hzp1) hU1)
  have t1 := (mul_pos (mul_pos hzp1 hs1) hU1)
  have t2 := (mul_pos (mul_pos hs1 hs1) hU1)
  have t3 := (mul_pos (mul_pos hzp1 hs1) hkp5)
  linarith [t0, t1, t2, t3]

theorem atmostone_52 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 1], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 1], ![0, 2], ![0, 1]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_52_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_52_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_52_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_52_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_52_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_52_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_52_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_52_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_56_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((z0^2 - z0*z1) : ℝ) 0 with hg2 | hg2 | hg2
  · have hgs2 : 0 < -1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hN0)
    have t1 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hgs2) hN0)
    have t2 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hgs2) hgs2) hN0)
    have t3 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hgs2) hN0)
    have t4 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs2) hgs2) hN0)
    have t5 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hzp1) hgs2) hN0)
    have t6 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hgs2) hN0)
    have t7 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hgs2) hN0)
    have t8 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hgs2) hN0)
    have t9 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t10 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hU0)
    have t11 := (mul_pos (mul_pos (mul_pos hs0 hgs2) hgs2) hU0)
    have t12 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hU0)
    have t13 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp0) hgs2) hU0)
    have t14 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hs0) hU0)
    have t15 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hs1) hU0)
    have t16 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hgs2) hU0)
    have t17 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hs1) hU0)
    have t18 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hgs2) hgs2) hgs2) hU0)
    have t19 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hgs2) hgs2) hgs2) hU0)
    have t20 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hzp1) hgs2) hU0)
    have t21 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hgs2) hU1)
    have t22 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hU1)
    have t23 := (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hU1)
    have t24 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hU1)
    have t25 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hgs2) hU1)
    have t26 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hs0) hU1)
    have t27 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hgs2) hU1)
    have t28 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hs1) hU1)
    have t29 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hgs2) hU1)
    have t30 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hgs2) hU1)
    have t31 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hgs2) hU1)
    have t32 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hgs2) hgs2) hU1)
    have t33 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hgs2) hP2a)
    have t34 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hgs2) hgs2) hgs2) hP2a)
    have t35 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hgs2) hP2a)
    have t36 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hgs2) hgs2) hP2a)
    have t37 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hgs2) hP2a)
    have t38 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs2) hgs2) hP2a)
    have t39 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hgs2) hP2a)
    have t40 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hgs2) hgs2) hgs2) hP2a)
    have t41 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hgs2) hP2a)
    have t42 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hgs2) hP2a)
    have t43 := (mul_pos (mul_pos (mul_pos hgs2 hgs2) hgs2) hP2b)
    have t44 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp0) hgs2) hP2b)
    have t45 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hgs2) hP2b)
    have t46 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hgs2) hP2b)
    have t47 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hgs2) hP2b)
    have t48 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hgs2) hgs2) hP2b)
    have t49 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs2) hgs2) hP2b)
    have t50 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hzp1) hgs2) hP2b)
    have t51 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hgs2) hP2b)
    have t52 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hgs2) hP2b)
    have t53 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs2) hkp0)
    have t54 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hs1) hkp0)
    have t55 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hs1) hkp0)
    have t56 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hs1) hkp0)
    have t57 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hgs2) hkp0)
    have t58 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hgs2) hkp0)
    have t59 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs2) hgs2) hkp0)
    have t60 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hgs2) hkp0)
    have t61 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hgs2) hgs2) hkp0)
    have t62 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hgs2) hkp0)
    have t63 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hgs2) hgs2) hgs2) hkp0)
    have t64 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hgs2) hkp0)
    have t65 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hgs2) hkp0)
    have t66 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hkp1)
    have t67 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs2) hkp1)
    have t68 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs2) hkp1)
    have t69 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hs1) hkp1)
    have t70 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hgs2) hkp1)
    have t71 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hgs2) hkp1)
    have t72 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hgs2) hkp1)
    have t73 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs2) hgs2) hkp1)
    have t74 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hgs2) hgs2) hgs2) hkp1)
    have t75 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hgs2) hkp1)
    have t76 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hgs2) hkp1)
    have t77 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hgs2) hkp1)
    have t78 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hgs2) hgs2) hgs2) hkp1)
    have t79 := (mul_pos (mul_pos (mul_pos (mul_pos hgs2 hgs2) hgs2) hgs2) hkp1)
    have t80 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hs1) hkp5)
    have t81 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hs1) hkp5)
    have t82 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hgs2) hkp5)
    have t83 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hgs2) hkp5)
    have t84 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hgs2) hkp5)
    have t85 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hgs2) hkp5)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76, t77, t78, t79, t80, t81, t82, t83, t84, t85]
  · have t0 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp0) hN0)
    have t1 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hN0)
    have t2 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hN0)
    have t3 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hN0)
    have t4 := (mul_pos (mul_pos hzp0 hs0) hU1)
    have t5 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp0) hU1)
    have t6 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hU1)
    have t7 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hU1)
    have t8 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hkp1)
    have t9 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hkp1)
    have t10 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hkp1)
    have t11 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hkp5)
    have t12 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hkp5)
    have t13 := mul_eq_zero_of_right ((k 1*x 0^2) : ℝ) hg2
    have t14 := mul_eq_zero_of_right ((k 5*x 1^2) : ℝ) hg2
    have t15 := mul_eq_zero_of_right ((k 1*x 0^2*z0) : ℝ) hg2
    have t16 := mul_eq_zero_of_right ((k 5*x 1^2*z0) : ℝ) hg2
    have t17 := mul_eq_zero_of_right ((k 2*x 0^2*z0 - k 3*x 0*x 1*z0) : ℝ) hg2
    have t18 := mul_eq_zero_of_right ((k 1*x 0^2*z1) : ℝ) hg2
    have t19 := mul_eq_zero_of_right ((k 5*x 1^2*z1) : ℝ) hg2
    have t20 := mul_eq_zero_of_right ((k 2*x 0^2*z1 - k 3*x 0*x 1*z1) : ℝ) hg2
    have t21 := mul_eq_zero_of_right ((k 1*x 0^2*z0^3) : ℝ) hg2
    have t22 := mul_eq_zero_of_right ((k 1*x 0^2*z0^2*z1) : ℝ) hg2
    have t23 := mul_eq_zero_of_right ((k 2*x 0^2*z0^2*z1 - k 3*x 0*x 1*z0^2*z1) : ℝ) hg2
    have t24 := mul_eq_zero_of_right ((k 2*x 0^2*z0*z1^2 - k 3*x 0*x 1*z0*z1^2) : ℝ) hg2
    have c0_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0^3) : ℝ) hg2
    have c1_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0*z1^2 + k 2*x 0^2*z1^2) : ℝ) hg2
    have c2_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z1^3 + k 2*x 0^2*z1^2) : ℝ) hg2
    have c3_2 := mul_eq_zero_of_right ((k 2*x 0^2*z1^3 - 2*k 2*x 0^2*z1^2 + k 2*x 0^2*z1) : ℝ) hg2
    have c4_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2 + k 2*x 0^2*z0) : ℝ) hg2
    have c5_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0^3) : ℝ) hg2
    have c6_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^3 + k 2*x 0^2*z0^2) : ℝ) hg2
    have c7_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^3 + 3*k 2*x 0^2*z0^2 - 3*k 2*x 0^2*z0 + k 2*x 0^2) : ℝ) hg2
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, c0_2, c1_2, c2_2, c3_2, c4_2, c5_2, c6_2, c7_2]
  · have hgs2 : 0 < 1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hN0)
    have t1 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hs1) hN0)
    have t2 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hs1) hN0)
    have t3 := (mul_pos (mul_pos hzp0 hs1) hU1)
    have t4 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hU1)
    have t5 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs2) hU1)
    have t6 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hU1)
    have t7 := (mul_pos (mul_pos (mul_pos hs0 hs1) hgs2) hU1)
    have t8 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp0) hgs2) hU1)
    have t9 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp1) hgs2) hU1)
    have t10 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hzp1) hU1)
    have t11 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hzp1) hU1)
    have t12 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hgs2) hU1)
    have t13 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hgs2) hU1)
    have t14 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hzp1) hU1)
    have t15 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hs1) hU1)
    have t16 := (mul_pos hgs2 hP2a)
    have t17 := (mul_pos (mul_pos (mul_pos hs0 hs1) hgs2) hP2a)
    have t18 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp1) hgs2) hP2a)
    have t19 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hs0) hP2a)
    have t20 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hs1) hP2a)
    have t21 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hgs2) hP2a)
    have t22 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hgs2) hgs2) hP2a)
    have t23 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hgs2) hgs2) hgs2) hP2a)
    have t24 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hgs2) hP2a)
    have t25 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hs1) hP2a)
    have t26 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hgs2) hgs2) hP2a)
    have t27 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hgs2) hgs2) hgs2) hP2a)
    have t28 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hzp1) hP2b)
    have t29 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hs1) hP2b)
    have t30 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hs1) hP2b)
    have t31 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hs1) hP2b)
    have t32 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hkp1)
    have t33 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hzp1) hkp1)
    have t34 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hgs2) hkp5)
    have t35 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hs1) hkp5)
    have t36 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hs1) hkp5)
    have t37 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hs1) hkp5)
    have t38 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hgs2) hkp5)
    have t39 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hgs2) hkp5)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39]

set_option maxHeartbeats 20000000 in
theorem case_56_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0 - k 3*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0 - k 3*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0 + k 3*x 0*x 1) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t1 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t4 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp0)
  have t6 := (mul_pos (mul_pos hs0 hs0) hkp0)
  have t7 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t8 := (mul_pos (mul_pos hs0 hs0) hkp1)
  have t9 := (mul_pos (mul_pos hzp0 hs0) hkp3)
  have t10 := mul_eq_zero_of_right ((1) : ℝ) zN1
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]

set_option maxHeartbeats 20000000 in
theorem case_56_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < 1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp0)
  have t4 := (mul_pos (mul_pos hs0 hs0) hkp0)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t6 := (mul_pos (mul_pos hzp0 hs0) hkp2)
  have t7 := (mul_pos (mul_pos hzp0 hs1) hkp3)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7]

set_option maxHeartbeats 20000000 in
theorem case_56_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have zN0 : ((k 3*x 0*x 1*z1 - k 3*x 0*x 1) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-k 3*x 0*x 1*z1 + k 3*x 0*x 1 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 2*x 0^2*z1 + k 2*x 0^2 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-k 3*x 0*x 1*z1 + k 3*x 0*x 1 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 2*x 0^2*z1 + k 2*x 0^2 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp1 hzp1) hU1)
  have t1 := (mul_pos (mul_pos hzp1 hs1) hU1)
  have t2 := (mul_pos (mul_pos hs1 hs1) hU1)
  have t3 := (mul_pos (mul_pos hzp1 hs1) hkp2)
  have t4 := (mul_pos (mul_pos hs1 hs1) hkp2)
  have t5 := (mul_pos (mul_pos hzp1 hs1) hkp5)
  linarith [t0, t1, t2, t3, t4, t5]

theorem atmostone_56 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![0, 1]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_56_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_56_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_56_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_56_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_56_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_56_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_56_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_56_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_57_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((z0^2 - z1^2) : ℝ) 0 with hg2 | hg2 | hg2
  · have hgs2 : 0 < -1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp0) hgs2) hN0)
    have t1 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hgs2) hN0)
    have t2 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hgs2) hN0)
    have t3 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hgs2) hN0)
    have t4 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs2) hgs2) hN0)
    have t5 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hgs2) hN0)
    have t6 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hgs2) hgs2) hN0)
    have t7 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hzp1) hgs2) hN0)
    have t8 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hgs2) hN0)
    have t9 := (mul_pos (mul_pos hzp0 hgs2) hU0)
    have t10 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hU0)
    have t11 := (mul_pos (mul_pos (mul_pos hs0 hs0) hgs2) hU0)
    have t12 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hgs2) hU0)
    have t13 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hU0)
    have t14 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hU0)
    have t15 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hs0) hU0)
    have t16 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hs1) hU0)
    have t17 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp1) hs1) hU0)
    have t18 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hgs2) hgs2) hU0)
    have t19 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hgs2) hU0)
    have t20 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hgs2) hU0)
    have t21 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hzp1) hs1) hU0)
    have t22 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hs1) hU0)
    have t23 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hgs2) hU0)
    have t24 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hgs2) hU0)
    have t25 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hgs2) hgs2) hU0)
    have t26 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hgs2) hU0)
    have t27 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hgs2) hU0)
    have t28 := (mul_pos (mul_pos hs0 hgs2) hU1)
    have t29 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hU1)
    have t30 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hU1)
    have t31 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hU1)
    have t32 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp0) hs0) hU1)
    have t33 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hgs2) hU1)
    have t34 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hs1) hU1)
    have t35 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hs1) hU1)
    have t36 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hs1) hU1)
    have t37 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hzp1) hU1)
    have t38 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hgs2) hU1)
    have t39 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hs1) hU1)
    have t40 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hP2a)
    have t41 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hgs2) hP2a)
    have t42 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hgs2) hgs2) hP2a)
    have t43 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hgs2) hP2a)
    have t44 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs2) hgs2) hP2a)
    have t45 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hgs2) hP2a)
    have t46 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hgs2) hP2a)
    have t47 := (mul_pos hgs2 hP2b)
    have t48 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hgs2) hP2b)
    have t49 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs2) hgs2) hP2b)
    have t50 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hgs2) hgs2) hgs2) hP2b)
    have t51 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hgs2) hP2b)
    have t52 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hgs2) hgs2) hP2b)
    have t53 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hgs2) hP2b)
    have t54 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hgs2) hgs2) hP2b)
    have t55 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hgs2) hgs2) hgs2) hP2b)
    have t56 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hgs2) hgs2) hP2b)
    have t57 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hgs2) hP2b)
    have t58 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hgs2) hP2b)
    have t59 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hkp0)
    have t60 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hkp0)
    have t61 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs2) hkp0)
    have t62 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hkp0)
    have t63 := (mul_pos (mul_pos (mul_pos hgs2 hgs2) hgs2) hkp0)
    have t64 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hs0) hkp0)
    have t65 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hgs2) hkp0)
    have t66 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hs1) hkp0)
    have t67 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hgs2) hkp0)
    have t68 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hs1) hkp0)
    have t69 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hzp1) hkp0)
    have t70 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hgs2) hkp0)
    have t71 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hgs2) hgs2) hkp0)
    have t72 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs2) hgs2) hkp0)
    have t73 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hgs2) hkp0)
    have t74 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hgs2) hkp0)
    have t75 := (mul_pos (mul_pos (mul_pos hzp0 hgs2) hgs2) hkp1)
    have t76 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs2) hkp1)
    have t77 := (mul_pos (mul_pos (mul_pos hzp1 hgs2) hgs2) hkp1)
    have t78 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hs0) hkp1)
    have t79 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hs1) hkp1)
    have t80 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hzp1) hkp1)
    have t81 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hgs2) hkp1)
    have t82 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hs1) hkp1)
    have t83 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hgs2) hkp1)
    have t84 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hgs2) hkp1)
    have t85 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hs1) hkp1)
    have t86 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hgs2) hkp1)
    have t87 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hs1) hkp1)
    have t88 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hgs2) hgs2) hkp1)
    have t89 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hgs2) hkp1)
    have t90 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hs1) hkp5)
    have t91 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hs1) hkp5)
    have t92 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hgs2) hkp5)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76, t77, t78, t79, t80, t81, t82, t83, t84, t85, t86, t87, t88, t89, t90, t91, t92]
  · have t0 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp1) hN0)
    have t1 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hN0)
    have t2 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hN0)
    have t3 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp0) hU1)
    have t4 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hU1)
    have t5 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hU1)
    have t6 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hU1)
    have t7 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hU1)
    have t8 := (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hU1)
    have t9 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hU1)
    have t10 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hkp1)
    have t11 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hkp1)
    have t12 := (mul_pos (mul_pos hzp1 hs1) hkp5)
    have t13 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hkp5)
    have t14 := mul_eq_zero_of_right ((k 5*x 1^2) : ℝ) hg2
    have t15 := mul_eq_zero_of_right ((k 5*x 1^2*z1) : ℝ) hg2
    have t16 := mul_eq_zero_of_right ((k 2*x 0^2*z1 - k 3*x 1^2*z1) : ℝ) hg2
    have t17 := mul_eq_zero_of_right ((k 5*x 1^2*z0*z1) : ℝ) hg2
    have t18 := mul_eq_zero_of_right ((k 2*x 0^2*z0*z1 - k 3*x 1^2*z0*z1) : ℝ) hg2
    have t19 := mul_eq_zero_of_right ((k 5*x 1^2*z1^2) : ℝ) hg2
    have t20 := mul_eq_zero_of_right ((k 2*x 0^2*z1^2 - k 3*x 1^2*z1^2) : ℝ) hg2
    have t21 := mul_eq_zero_of_right ((k 5*x 1^2*z0*z1^2) : ℝ) hg2
    have t22 := mul_eq_zero_of_right ((k 2*x 0^2*z0*z1^2 - k 3*x 1^2*z0*z1^2) : ℝ) hg2
    have t23 := mul_eq_zero_of_right ((k 5*x 1^2*z1^3) : ℝ) hg2
    have t24 := mul_eq_zero_of_right ((k 2*x 0^2*z1^3 - k 3*x 1^2*z1^3) : ℝ) hg2
    have c0_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0^2*z1) : ℝ) hg2
    have c1_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2*z1 + k 2*x 0^2*z0*z1) : ℝ) hg2
    have c2_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0^2*z1 - 2*k 2*x 0^2*z0*z1 + k 2*x 0^2*z1) : ℝ) hg2
    have c3_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0^3) : ℝ) hg2
    have c4_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^3 + k 2*x 0^2*z0^2) : ℝ) hg2
    have c5_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2*z1 + k 2*x 0^2*z0*z1) : ℝ) hg2
    have c6_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0*z1^2 - 2*k 2*x 0^2*z0*z1 + k 2*x 0^2*z0) : ℝ) hg2
    have c7_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^3 + 3*k 2*x 0^2*z0^2 - 3*k 2*x 0^2*z0 + k 2*x 0^2) : ℝ) hg2
    have c8_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0*z1^2 + 2*k 2*x 0^2*z0*z1 - k 2*x 0^2*z0 + k 2*x 0^2*z1^2 - 2*k 2*x 0^2*z1 + k 2*x 0^2) : ℝ) hg2
    have c9_2 := mul_eq_zero_of_right ((k 2*x 0^2*z1^3 - 2*k 2*x 0^2*z1^2 + k 2*x 0^2*z1) : ℝ) hg2
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, c0_2, c1_2, c2_2, c3_2, c4_2, c5_2, c6_2, c7_2, c8_2, c9_2]
  · have hgs2 : 0 < 1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos (mul_pos hzp1 hzp1) hN0)
    have t1 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hN0)
    have t2 := (mul_pos (mul_pos (mul_pos hzp0 hzp1) hgs2) hN0)
    have t3 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hN0)
    have t4 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs2) hN0)
    have t5 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hN0)
    have t6 := (mul_pos hs0 hU1)
    have t7 := (mul_pos hzp1 hU1)
    have t8 := (mul_pos hgs2 hU1)
    have t9 := (mul_pos (mul_pos hzp0 hs0) hU1)
    have t10 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp1) hU1)
    have t11 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hU1)
    have t12 := (mul_pos (mul_pos (mul_pos hzp0 hgs2) hgs2) hU1)
    have t13 := (mul_pos (mul_pos (mul_pos hs0 hs0) hgs2) hU1)
    have t14 := (mul_pos (mul_pos (mul_pos hs0 hgs2) hgs2) hU1)
    have t15 := (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hU1)
    have t16 := (mul_pos (mul_pos (mul_pos hs1 hs1) hgs2) hU1)
    have t17 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hP2a)
    have t18 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hP2a)
    have t19 := (mul_pos (mul_pos (mul_pos hzp0 hgs2) hgs2) hP2a)
    have t20 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hP2a)
    have t21 := (mul_pos (mul_pos (mul_pos hs0 hs0) hgs2) hP2a)
    have t22 := (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hP2a)
    have t23 := (mul_pos (mul_pos (mul_pos hs0 hgs2) hgs2) hP2a)
    have t24 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hzp1) hP2a)
    have t25 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hP2a)
    have t26 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hP2a)
    have t27 := (mul_pos (mul_pos (mul_pos hs1 hs1) hgs2) hP2a)
    have t28 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hkp1)
    have t29 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hkp1)
    have t30 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hkp1)
    have t31 := (mul_pos (mul_pos hzp1 hgs2) hkp5)
    have t32 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hkp5)
    have t33 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hkp5)
    have t34 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hkp5)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34]

set_option maxHeartbeats 20000000 in
theorem case_57_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos hs0 hkp0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp2)
  have t6 := (mul_pos hs0 hkp3)
  linarith [t0, t1, t2, t3, t4, t5, t6]

set_option maxHeartbeats 20000000 in
theorem case_57_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < 1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU1)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU1)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU1)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp2)
  have t4 := (mul_pos (mul_pos hzp0 hs1) hkp2)
  have t5 := (mul_pos (mul_pos hs0 hzp1) hkp2)
  have t6 := (mul_pos (mul_pos hzp0 hs1) hkp3)
  have t7 := (mul_pos (mul_pos hs0 hs1) hkp3)
  have t8 := (mul_pos (mul_pos hs1 hs1) hkp3)
  have t9 := (mul_pos (mul_pos hzp1 hs1) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]

set_option maxHeartbeats 20000000 in
theorem case_57_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have zN0 : ((2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-2*k 2*x 0^2*z1 + 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-2*k 2*x 0^2*z1 + 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp1 hzp1) hU1)
  have t1 := (mul_pos (mul_pos hzp1 hs1) hU1)
  have t2 := (mul_pos (mul_pos hs1 hs1) hU1)
  have t3 := (mul_pos hs1 hkp2)
  have t4 := (mul_pos (mul_pos hzp1 hs1) hkp3)
  have t5 := (mul_pos (mul_pos hzp1 hs1) hkp5)
  linarith [t0, t1, t2, t3, t4, t5]

theorem atmostone_57 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0], ![0, 2], ![0, 1]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_57_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_57_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_57_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_57_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_57_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_57_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_57_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_57_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_58_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 1], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 1], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 1], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 1], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0*x 1) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1 + k 3*x 1^2*z1^2 - k 3*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1*z0 - k 3*x 1^2*z0 + k 3*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1 + k 3*x 1^2*z1^2 - k 3*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1*z0 - k 3*x 1^2*z0 + k 3*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0*x 1*z0*z1 - k 2*x 0*x 1 - k 3*x 1^2*z1^2 + k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0*x 1*z0*z1 - k 2*x 0*x 1*z1 - k 3*x 1^2*z1^2 + k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 2*x 0*x 1*z0*z1 - k 2*x 0*x 1 - k 3*x 1^2*z1^2 + k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((k 2*x 0*x 1*z0*z1 - k 2*x 0*x 1*z1 - k 3*x 1^2*z1^2 + k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((z0*z1 - z1^2) : ℝ) 0 with hg2 | hg2 | hg2
  · have hgs2 : 0 < -1 * ((z0*z1 - z1^2) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos hgs2 hN0)
    have t1 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hgs2) hN0)
    have t2 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hgs2) hN0)
    have t3 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hgs2) hN0)
    have t4 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hgs2) hgs2) hN0)
    have t5 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hgs2) hN0)
    have t6 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hgs2) hgs2) hgs2) hN0)
    have t7 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hgs2) hgs2) hgs2) hN0)
    have t8 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hgs2) hN0)
    have t9 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hgs2) hN0)
    have t10 := (mul_pos (mul_pos hzp0 hgs2) hU0)
    have t11 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs2) hU0)
    have t12 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hU0)
    have t13 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hzp1) hU0)
    have t14 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp1) hs1) hU0)
    have t15 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hgs2) hgs2) hU0)
    have t16 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hgs2) hU0)
    have t17 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hgs2) hU0)
    have t18 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hs1) hU0)
    have t19 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hgs2) hgs2) hU0)
    have t20 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hgs2) hgs2) hgs2) hU0)
    have t21 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hgs2) hgs2) hgs2) hU0)
    have t22 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hs1) hU0)
    have t23 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hgs2) hU0)
    have t24 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hgs2) hU0)
    have t25 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hU1)
    have t26 := (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hU1)
    have t27 := (mul_pos (mul_pos (mul_pos hzp0 hzp1) hgs2) hU1)
    have t28 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hU1)
    have t29 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hU1)
    have t30 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hzp1) hU1)
    have t31 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hgs2) hgs2) hU1)
    have t32 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hgs2) hgs2) hgs2) hU1)
    have t33 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hs1) hU1)
    have t34 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hgs2) hgs2) hgs2) hU1)
    have t35 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hgs2) hU1)
    have t36 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hgs2) hgs2) hU1)
    have t37 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hgs2) hP2a)
    have t38 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hgs2) hP2a)
    have t39 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hgs2) hP2a)
    have t40 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hgs2) hP2a)
    have t41 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hgs2) hP2a)
    have t42 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hgs2) hgs2) hP2a)
    have t43 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hgs2) hP2a)
    have t44 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hgs2) hP2a)
    have t45 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hgs2) hP2a)
    have t46 := (mul_pos (mul_pos hs0 hgs2) hP2b)
    have t47 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hzp1) hgs2) hP2b)
    have t48 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hgs2) hP2b)
    have t49 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs2) hkp0)
    have t50 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs2) hkp0)
    have t51 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hkp0)
    have t52 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hgs2) hkp0)
    have t53 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hzp1) hkp0)
    have t54 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hzp1) hkp0)
    have t55 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hgs2) hkp0)
    have t56 := (mul_pos (mul_pos (mul_pos hzp1 hgs2) hgs2) hkp1)
    have t57 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hgs2) hkp1)
    have t58 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hgs2) hkp1)
    have t59 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hgs2) hkp1)
    have t60 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hs1) hkp1)
    have t61 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hgs2) hkp1)
    have t62 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hzp1) hkp1)
    have t63 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hgs2) hkp1)
    have t64 := (mul_pos (mul_pos (mul_pos hs0 hs1) hgs2) hkp5)
    have t65 := (mul_pos (mul_pos (mul_pos hs1 hgs2) hgs2) hkp5)
    have t66 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hs1) hkp5)
    have t67 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hs1) hkp5)
    have t68 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hgs2) hkp5)
    have t69 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hgs2) hkp5)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69]
  · have t0 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp1) hU0)
    have t1 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hU0)
    have t2 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hU0)
    have t3 := (mul_pos hzp0 hU1)
    have t4 := (mul_pos (mul_pos hs0 hzp1) hkp0)
    have t5 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hkp1)
    have t6 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hkp5)
    have t7 := mul_eq_zero_of_right ((k 5*x 1^2*z0) : ℝ) hg2
    have t8 := mul_eq_zero_of_right ((k 2*x 0*x 1*z1 - k 3*x 1^2*z1) : ℝ) hg2
    have c0_2 := mul_eq_zero_of_right ((k 2*x 0*x 1*z0^2*z1) : ℝ) hg2
    have c1_2 := mul_eq_zero_of_right ((-k 2*x 0*x 1*z0^2*z1 + k 2*x 0*x 1*z0*z1) : ℝ) hg2
    have c2_2 := mul_eq_zero_of_right ((k 2*x 0*x 1*z0^2*z1 - 2*k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1*z1) : ℝ) hg2
    have c3_2 := mul_eq_zero_of_right ((k 2*x 0*x 1*z0) : ℝ) hg2
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, c0_2, c1_2, c2_2, c3_2]
  · have hgs2 : 0 < 1 * ((z0*z1 - z1^2) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos (mul_pos hs0 hgs2) hN0)
    have t1 := (mul_pos (mul_pos hzp1 hs1) hN0)
    have t2 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hN0)
    have t3 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hzp1) hN0)
    have t4 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hgs2) hN0)
    have t5 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hN0)
    have t6 := (mul_pos (mul_pos hzp0 hgs2) hU0)
    have t7 := (mul_pos hs0 hU1)
    have t8 := (mul_pos (mul_pos hzp0 hs1) hU1)
    have t9 := (mul_pos (mul_pos hs1 hgs2) hU1)
    have t10 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hU1)
    have t11 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp1) hU1)
    have t12 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hU1)
    have t13 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs2) hU1)
    have t14 := (mul_pos (mul_pos (mul_pos hs0 hs1) hgs2) hU1)
    have t15 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hzp1) hU1)
    have t16 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hU1)
    have t17 := (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hU1)
    have t18 := (mul_pos (mul_pos hzp0 hzp0) hP2a)
    have t19 := (mul_pos (mul_pos hzp0 hs1) hP2a)
    have t20 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hP2a)
    have t21 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hP2a)
    have t22 := (mul_pos hs0 hP2b)
    have t23 := (mul_pos (mul_pos hs0 hgs2) hP2b)
    have t24 := (mul_pos (mul_pos hs1 hgs2) hP2b)
    have t25 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hP2b)
    have t26 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hP2b)
    have t27 := (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hP2b)
    have t28 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hkp0)
    have t29 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hkp1)
    have t30 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hkp1)
    have t31 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hkp1)
    have t32 := (mul_pos (mul_pos hs0 hzp1) hkp5)
    have t33 := (mul_pos (mul_pos hs0 hgs2) hkp5)
    have t34 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hkp5)
    have t35 := (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hkp5)
    have t36 := (mul_pos (mul_pos (mul_pos hzp0 hzp1) hgs2) hkp5)
    have t37 := (mul_pos (mul_pos (mul_pos hzp0 hgs2) hgs2) hkp5)
    have t38 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hkp5)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38]

set_option maxHeartbeats 20000000 in
theorem case_58_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 1], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 1], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 1], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 1], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0*x 1) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*x 1*z0 + k 2*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1^2*z0 + k 3*x 1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*x 1*z0 + k 2*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1^2*z0 + k 3*x 1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 2*x 0*x 1*z0 - k 2*x 0*x 1) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t1 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp0)
  have t5 := (mul_pos hs0 hkp1)
  have t6 := (mul_pos (mul_pos hzp0 hs0) hkp3)
  have t7 := mul_eq_zero_of_right ((1) : ℝ) zN1
  have t8 := mul_eq_zero_of_right ((z0) : ℝ) zN1
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8]

set_option maxHeartbeats 20000000 in
theorem case_58_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 1], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 1], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 1], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 1], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < 1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0*x 1) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1 + k 3*x 1^2*z1^2 - k 3*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1*z0 - k 3*x 1^2*z0 + k 3*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1 + k 3*x 1^2*z1^2 - k 3*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1*z0 - k 3*x 1^2*z0 + k 3*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0*x 1*z0*z1 - k 2*x 0*x 1 - k 3*x 1^2*z1^2 + k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0*x 1*z0*z1 - k 2*x 0*x 1*z1 - k 3*x 1^2*z1^2 + k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 2*x 0*x 1*z0*z1 - k 2*x 0*x 1 - k 3*x 1^2*z1^2 + k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((k 2*x 0*x 1*z0*z1 - k 2*x 0*x 1*z1 - k 3*x 1^2*z1^2 + k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU1)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU1)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU1)
  have t3 := (mul_pos (mul_pos hs0 hzp1) hkp2)
  have t4 := (mul_pos (mul_pos hzp0 hs1) hkp3)
  have t5 := (mul_pos (mul_pos hs0 hs1) hkp3)
  have t6 := (mul_pos (mul_pos hs1 hs1) hkp3)
  have t7 := (mul_pos (mul_pos hzp1 hs1) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7]

set_option maxHeartbeats 20000000 in
theorem case_58_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 1], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 1], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 1], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 1], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0*x 1) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have zN0 : ((-k 2*x 0*x 1*z1 + k 2*x 0*x 1 + k 3*x 1^2*z1^2 - k 3*x 1^2) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((k 2*x 0*x 1*z1 - k 2*x 0*x 1 - k 3*x 1^2*z1^2 + k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 3*x 1^2*z1^2 + k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 2*x 0*x 1*z1 - k 2*x 0*x 1 - k 3*x 1^2*z1^2 + k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 3*x 1^2*z1^2 + k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp1 hzp1) hU1)
  have t1 := (mul_pos (mul_pos hzp1 hs1) hU1)
  have t2 := (mul_pos (mul_pos hs1 hs1) hU1)
  have t3 := (mul_pos (mul_pos hzp1 hs1) hkp3)
  have t4 := (mul_pos (mul_pos hzp1 hs1) hkp5)
  linarith [t0, t1, t2, t3, t4]

theorem atmostone_58 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 1], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 1], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 1], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 1], ![0, 2], ![0, 1]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_58_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_58_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_58_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_58_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_58_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_58_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_58_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_58_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_59_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1^2*z1^2 - 2*k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1^2*z0 + 2*k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1^2*z1^2 - 2*k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1^2*z0 + 2*k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + 2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + 2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2*z1 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + 2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + 2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2*z1 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp1 hzp1) hN0)
  have t1 := (mul_pos (mul_pos hzp1 hs1) hN0)
  have t2 := (mul_pos (mul_pos hs1 hs1) hN0)
  have t3 := (mul_pos (mul_pos hzp1 hzp1) hN1)
  have t4 := (mul_pos (mul_pos hzp1 hs1) hN1)
  have t5 := (mul_pos (mul_pos hs1 hs1) hN1)
  have t6 := (mul_pos hs0 hkp1)
  have t7 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7]

set_option maxHeartbeats 20000000 in
theorem case_59_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0 - k 3*x 0*x 1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1^2*z0 + 2*k 5*x 1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0 - k 3*x 0*x 1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1^2*z0 + 2*k 5*x 1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0 + k 3*x 0*x 1 + 2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t1 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t4 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t5 := (mul_pos hs0 hkp0)
  have t6 := (mul_pos (mul_pos hzp0 hs0) hkp0)
  have t7 := (mul_pos hs0 hkp1)
  have t8 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t9 := (mul_pos (mul_pos hzp0 hs0) hkp3)
  have t10 := (mul_pos hs0 hkp5)
  have t11 := (mul_pos (mul_pos hzp0 hs0) hkp5)
  have t12 := mul_eq_zero_of_right ((1) : ℝ) zN1
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12]

set_option maxHeartbeats 20000000 in
theorem case_59_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < 1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1^2*z1^2 - 2*k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1^2*z0 + 2*k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1^2*z1^2 - 2*k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1^2*z0 + 2*k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + 2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + 2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2*z1 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + 2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + 2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2*z1 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp0)
  have t4 := (mul_pos (mul_pos hs0 hs0) hkp0)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t6 := (mul_pos (mul_pos hzp0 hs0) hkp2)
  have t7 := (mul_pos (mul_pos hzp0 hs1) hkp3)
  have t8 := (mul_pos (mul_pos hzp0 hs0) hkp4)
  have t9 := (mul_pos (mul_pos hzp0 hs1) hkp5)
  have t10 := (mul_pos (mul_pos hs0 hzp1) hkp5)
  have t11 := (mul_pos (mul_pos hzp1 hs1) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11]

set_option maxHeartbeats 20000000 in
theorem case_59_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 0]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have zN0 : ((k 3*x 0*x 1*z1 - k 3*x 0*x 1 + 2*k 5*x 1^2*z1^2 - 2*k 5*x 1^2) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-k 3*x 0*x 1*z1 + k 3*x 0*x 1 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 2*x 0^2*z1 + k 2*x 0^2 - 2*k 4*x 0^2*z1 + 2*k 4*x 0^2 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-k 3*x 0*x 1*z1 + k 3*x 0*x 1 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 2*x 0^2*z1 + k 2*x 0^2 - 2*k 4*x 0^2*z1 + 2*k 4*x 0^2 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := hN1
  have t1 := mul_eq_zero_of_right ((1) : ℝ) zN0
  linarith [t0, t1]

theorem atmostone_59 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 0]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_59_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_59_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_59_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_59_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_59_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_59_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_59_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_59_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_60_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hN0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t3 := (mul_pos (mul_pos hzp1 hzp1) hN1)
  have t4 := (mul_pos (mul_pos hzp1 hs1) hN1)
  have t5 := (mul_pos (mul_pos hs1 hs1) hN1)
  have t6 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t7 := (mul_pos (mul_pos hs0 hs0) hkp1)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7]

set_option maxHeartbeats 20000000 in
theorem case_60_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0 - k 3*x 0*x 1 - k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 - k 5*x 1^2*z0 + k 5*x 1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0 - k 3*x 0*x 1 - k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 - k 5*x 1^2*z0 + k 5*x 1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0 + k 3*x 0*x 1 + k 4*x 0*x 1*z0 - k 4*x 0*x 1) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hN0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t3 := (mul_pos hs0 hkp1)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t5 := mul_eq_zero_of_right ((1) : ℝ) zN1
  linarith [t0, t1, t2, t3, t4, t5]

set_option maxHeartbeats 20000000 in
theorem case_60_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < 1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos hs0 hU0)
  have t1 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hU0)
  have t2 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hs1) hU0)
  have t3 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hs1) hU0)
  have t4 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp0) hs1) hU1)
  have t5 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hs1) hU1)
  have t6 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hs1) hU1)
  have t7 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hkp0)
  have t8 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hzp1) hkp1)
  have t9 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hs1) hkp2)
  have t10 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hs1) hkp2)
  have t11 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hzp1) hkp2)
  have t12 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hs1) hkp2)
  have t13 := (mul_pos (mul_pos hs1 hs1) hkp5)
  have t14 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hkp5)
  have t15 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hkp5)
  have t16 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hs1) hkp5)
  have t17 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hs1) hkp5)
  have t18 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hs1) hkp5)
  have t19 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hzp1) hkp5)
  have t20 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hs1) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20]

set_option maxHeartbeats 20000000 in
theorem case_60_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have zN0 : ((k 3*x 0*x 1*z1 - k 3*x 0*x 1 - k 4*x 0*x 1*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-k 3*x 0*x 1*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 2*x 0^2*z1 + k 2*x 0^2 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-k 3*x 0*x 1*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 2*x 0^2*z1 + k 2*x 0^2 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := hN1
  have t1 := mul_eq_zero_of_right ((1) : ℝ) zN0
  linarith [t0, t1]

theorem atmostone_60 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_60_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_60_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_60_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_60_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_60_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_60_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_60_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_60_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_61_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2*z1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2*z1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t1 := (mul_pos (mul_pos hzp0 hzp1) hN0)
  have t2 := (mul_pos (mul_pos hzp0 hs1) hN0)
  have t3 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t4 := (mul_pos (mul_pos hzp1 hzp1) hN1)
  have t5 := (mul_pos (mul_pos hzp1 hs1) hN1)
  have t6 := (mul_pos (mul_pos hs1 hs1) hN1)
  have t7 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t8 := (mul_pos (mul_pos hs0 hs0) hkp1)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8]

set_option maxHeartbeats 20000000 in
theorem case_61_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 - k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2 - k 5*x 1^2*z0 + k 5*x 1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 - k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2 - k 5*x 1^2*z0 + k 5*x 1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 + k 4*x 0*x 1*z0 - k 4*x 0*x 1) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hN0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t4 := (mul_pos (mul_pos hs0 hs0) hkp1)
  have t5 := mul_eq_zero_of_right ((1) : ℝ) zN1
  linarith [t0, t1, t2, t3, t4, t5]

set_option maxHeartbeats 20000000 in
theorem case_61_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < 1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2*z1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2*z1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU1)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU1)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU1)
  have t3 := (mul_pos hs0 hkp2)
  have t4 := (mul_pos hs1 hkp2)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp2)
  have t6 := (mul_pos (mul_pos hzp0 hs1) hkp3)
  have t7 := (mul_pos (mul_pos hs0 hs1) hkp3)
  have t8 := (mul_pos (mul_pos hs1 hs1) hkp3)
  have t9 := (mul_pos (mul_pos hzp0 hs0) hkp4)
  have t10 := (mul_pos (mul_pos hs0 hs0) hkp4)
  have t11 := (mul_pos (mul_pos hs0 hs1) hkp4)
  have t12 := (mul_pos (mul_pos hzp0 hs1) hkp5)
  have t13 := (mul_pos (mul_pos hs0 hs1) hkp5)
  have t14 := (mul_pos (mul_pos hs1 hs1) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14]

set_option maxHeartbeats 20000000 in
theorem case_61_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have zN0 : ((2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2 - k 4*x 0*x 1*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0*x 1*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-2*k 2*x 0^2*z1 + 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0*x 1*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-2*k 2*x 0^2*z1 + 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := hN1
  have t1 := mul_eq_zero_of_right ((1) : ℝ) zN0
  linarith [t0, t1]

theorem atmostone_61 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_61_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_61_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_61_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_61_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_61_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_61_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_61_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_61_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

end CSTR.Cert2_4
