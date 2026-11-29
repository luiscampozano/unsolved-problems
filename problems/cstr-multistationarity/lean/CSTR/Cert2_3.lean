import CSTR.Injective

/-!
# At most one positive steady state: two-species three-reaction networks

Certificates of infeasibility found by linear programming and checked here by the kernel
(scripts/lean_certs2.py). No SMT solver is trusted.
-/

namespace CSTR.Cert2_3

open CSTR.Inj
set_option maxHeartbeats 20000000 in
theorem case_31_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp3 : 0 < ((k 3*x 0^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 0*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - k 4*x 0^2*z0^2 + k 4*x 0^2 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - k 4*x 0^2*z0^2 + k 4*x 0^2*z0 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - k 4*x 0^2*z0^2 + k 4*x 0^2 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - k 4*x 0^2*z0^2 + k 4*x 0^2*z0 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 4*x 0^2*z0^2 - k 4*x 0^2*z1 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((k 4*x 0^2*z0^2 - k 4*x 0^2*z1 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((z0^2 - z0*z1) : ℝ) 0 with hg4 | hg4 | hg4
  · have hgs4 : 0 < -1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := hU0
    have t1 := (mul_pos hzp0 hU0)
    have t2 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp0) hU0)
    have t3 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hgs4) hU0)
    have t4 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hU0)
    have t5 := (mul_pos (mul_pos (mul_pos hzp0 hgs4) hgs4) hU0)
    have t6 := (mul_pos (mul_pos (mul_pos hs0 hgs4) hgs4) hU0)
    have t7 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hzp1) hU0)
    have t8 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hU0)
    have t9 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs4) hU0)
    have t10 := (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hU0)
    have t11 := (mul_pos hzp0 hN1)
    have t12 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp0) hN1)
    have t13 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hN1)
    have t14 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hN1)
    have t15 := (mul_pos (mul_pos (mul_pos hs0 hs0) hgs4) hN1)
    have t16 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs4) hN1)
    have t17 := (mul_pos (mul_pos (mul_pos hs1 hgs4) hgs4) hN1)
    have t18 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hU1)
    have t19 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hgs4) hU1)
    have t20 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hU1)
    have t21 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs4) hU1)
    have t22 := (mul_pos (mul_pos (mul_pos hzp0 hgs4) hgs4) hU1)
    have t23 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hgs4) hU1)
    have t24 := (mul_pos (mul_pos (mul_pos hzp1 hgs4) hgs4) hU1)
    have t25 := (mul_pos (mul_pos (mul_pos hs1 hs1) hgs4) hU1)
    have t26 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hP4a)
    have t27 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hP4a)
    have t28 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hP4a)
    have t29 := (mul_pos (mul_pos (mul_pos hs0 hgs4) hgs4) hP4a)
    have t30 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hP4a)
    have t31 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs4) hP4a)
    have t32 := (mul_pos hzp1 hP4b)
    have t33 := (mul_pos (mul_pos hs1 hgs4) hP4b)
    have t34 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hgs4) hP4b)
    have t35 := (mul_pos (mul_pos (mul_pos hzp0 hgs4) hgs4) hP4b)
    have t36 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hP4b)
    have t37 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hP4b)
    have t38 := (mul_pos (mul_pos (mul_pos hs0 hs0) hgs4) hP4b)
    have t39 := (mul_pos (mul_pos (mul_pos hs0 hgs4) hgs4) hP4b)
    have t40 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hzp1) hP4b)
    have t41 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hP4b)
    have t42 := (mul_pos (mul_pos (mul_pos hzp1 hgs4) hgs4) hP4b)
    have t43 := (mul_pos (mul_pos hs0 hzp1) hkp0)
    have t44 := (mul_pos (mul_pos hs0 hgs4) hkp0)
    have t45 := (mul_pos (mul_pos hs1 hs1) hkp0)
    have t46 := (mul_pos (mul_pos hs1 hgs4) hkp0)
    have t47 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hgs4) hkp0)
    have t48 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hkp0)
    have t49 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hkp0)
    have t50 := (mul_pos (mul_pos (mul_pos hs0 hs1) hgs4) hkp0)
    have t51 := (mul_pos (mul_pos (mul_pos hs0 hgs4) hgs4) hkp0)
    have t52 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hkp0)
    have t53 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs4) hkp0)
    have t54 := (mul_pos (mul_pos (mul_pos hzp1 hgs4) hgs4) hkp0)
    have t55 := (mul_pos (mul_pos hs0 hgs4) hkp1)
    have t56 := (mul_pos (mul_pos hs1 hgs4) hkp1)
    have t57 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hkp1)
    have t58 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs4) hkp1)
    have t59 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hkp1)
    have t60 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs4) hkp1)
    have t61 := (mul_pos (mul_pos (mul_pos hzp0 hgs4) hgs4) hkp1)
    have t62 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs4) hkp1)
    have t63 := (mul_pos (mul_pos (mul_pos hs1 hgs4) hgs4) hkp1)
    have t64 := (mul_pos (mul_pos (mul_pos hgs4 hgs4) hgs4) hkp1)
    have t65 := (mul_pos (mul_pos hs1 hgs4) hkp3)
    have t66 := (mul_pos (mul_pos hgs4 hgs4) hkp3)
    have t67 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hkp3)
    have t68 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp3)
    have t69 := (mul_pos (mul_pos (mul_pos hzp0 hgs4) hgs4) hkp3)
    have t70 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs4) hkp3)
    have t71 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs4) hkp3)
    have t72 := (mul_pos (mul_pos (mul_pos hs1 hgs4) hgs4) hkp3)
    have t73 := (mul_pos (mul_pos (mul_pos hgs4 hgs4) hgs4) hkp3)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73]
  · have t0 := (mul_pos (mul_pos hs0 hs1) hU0)
    have t1 := (mul_pos (mul_pos hzp1 hzp1) hU0)
    have t2 := (mul_pos (mul_pos hzp1 hs1) hU0)
    have t3 := (mul_pos (mul_pos hzp0 hs0) hN1)
    have t4 := (mul_pos (mul_pos hzp0 hzp0) hU1)
    have t5 := (mul_pos (mul_pos hs0 hs0) hkp0)
    have t6 := (mul_pos (mul_pos hzp1 hs1) hkp0)
    have t7 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    have t8 := (mul_pos (mul_pos hzp0 hs0) hkp3)
    have t9 := mul_eq_zero_of_right ((k 1*x 0^2) : ℝ) hg4
    have t10 := mul_eq_zero_of_right ((k 3*x 0^2) : ℝ) hg4
    have t11 := mul_eq_zero_of_right ((k 1*x 0^2*z0) : ℝ) hg4
    have t12 := mul_eq_zero_of_right ((k 3*x 0^2*z0) : ℝ) hg4
    have t13 := mul_eq_zero_of_right ((k 0*z1) : ℝ) hg4
    have t14 := mul_eq_zero_of_right ((k 1*x 0^2*z1) : ℝ) hg4
    have t15 := mul_eq_zero_of_right ((k 3*x 0^2*z1) : ℝ) hg4
    have t16 := mul_eq_zero_of_right ((k 4*x 0^2*z1 - k 5*x 0*x 1*z1) : ℝ) hg4
    have t17 := mul_eq_zero_of_right ((k 1*x 0^2*z0*z1) : ℝ) hg4
    have t18 := mul_eq_zero_of_right ((k 3*x 0^2*z0*z1) : ℝ) hg4
    have t19 := mul_eq_zero_of_right ((k 4*x 0^2*z1^2 - k 5*x 0*x 1*z1^2) : ℝ) hg4
    have c0_4 := mul_eq_zero_of_right ((k 4*x 0^2*z0*z1 - k 4*x 0^2*z0 - k 4*x 0^2*z1 + k 4*x 0^2) : ℝ) hg4
    have c1_4 := mul_eq_zero_of_right ((k 4*x 0^2*z1^2) : ℝ) hg4
    have c2_4 := mul_eq_zero_of_right ((-k 4*x 0^2*z1^2 + k 4*x 0^2*z1) : ℝ) hg4
    have c3_4 := mul_eq_zero_of_right ((-k 4*x 0^2*z0^2 + k 4*x 0^2*z0) : ℝ) hg4
    have c4_4 := mul_eq_zero_of_right ((k 4*x 0^2*z0^2) : ℝ) hg4
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, c0_4, c1_4, c2_4, c3_4, c4_4]
  · have hgs4 : 0 < 1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp0 hs1) hU0)
    have t1 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hU0)
    have t2 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hU0)
    have t3 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp0) hs1) hU0)
    have t4 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp0) hgs4) hU0)
    have t5 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hgs4) hU0)
    have t6 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hzp1) hgs4) hU0)
    have t7 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hs1) hU0)
    have t8 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hgs4) hU0)
    have t9 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hzp1) hgs4) hU0)
    have t10 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hgs4) hU0)
    have t11 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp0) hgs4) hN1)
    have t12 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hzp1) hgs4) hN1)
    have t13 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hgs4) hN1)
    have t14 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hgs4) hgs4) hgs4) hN1)
    have t15 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hgs4) hN1)
    have t16 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hgs4) hgs4) hN1)
    have t17 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hgs4) hN1)
    have t18 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hgs4) hN1)
    have t19 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs4) hgs4) hN1)
    have t20 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hgs4) hgs4) hgs4) hN1)
    have t21 := (mul_pos (mul_pos hzp0 hs0) hU1)
    have t22 := (mul_pos (mul_pos hs1 hgs4) hU1)
    have t23 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hs0) hU1)
    have t24 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hzp1) hU1)
    have t25 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hgs4) hU1)
    have t26 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hzp1) hU1)
    have t27 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hgs4) hU1)
    have t28 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hgs4) hU1)
    have t29 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs4) hgs4) hU1)
    have t30 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hgs4) hU1)
    have t31 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hgs4) hgs4) hgs4) hU1)
    have t32 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hgs4) hgs4) hU1)
    have t33 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hgs4) hgs4) hP4a)
    have t34 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hgs4) hP4a)
    have t35 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hgs4) hgs4) hgs4) hP4a)
    have t36 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hgs4) hP4a)
    have t37 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hgs4) hgs4) hP4a)
    have t38 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hgs4) hP4a)
    have t39 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hgs4) hP4a)
    have t40 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hgs4) hgs4) hP4a)
    have t41 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hgs4) hP4a)
    have t42 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs4) hgs4) hP4a)
    have t43 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hgs4) hP4b)
    have t44 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs4) hgs4) hP4b)
    have t45 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hgs4) hgs4) hgs4) hP4b)
    have t46 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hgs4) hP4b)
    have t47 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hgs4) hgs4) hP4b)
    have t48 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hgs4) hgs4) hgs4) hP4b)
    have t49 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hzp1) hgs4) hP4b)
    have t50 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hgs4) hgs4) hgs4) hP4b)
    have t51 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs4) hkp0)
    have t52 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs4) hkp0)
    have t53 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hs0) hkp0)
    have t54 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hzp1) hkp0)
    have t55 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hs1) hkp0)
    have t56 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs4) hgs4) hkp0)
    have t57 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hgs4) hgs4) hkp0)
    have t58 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hs1) hkp1)
    have t59 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hgs4) hkp1)
    have t60 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hzp1) hkp1)
    have t61 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hgs4) hkp1)
    have t62 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs4) hgs4) hkp1)
    have t63 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hgs4) hkp1)
    have t64 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hgs4) hgs4) hgs4) hkp1)
    have t65 := (mul_pos (mul_pos (mul_pos hs0 hs0) hgs4) hkp3)
    have t66 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hgs4) hkp3)
    have t67 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hzp1) hkp3)
    have t68 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hgs4) hkp3)
    have t69 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs4) hgs4) hkp3)
    have t70 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hgs4) hgs4) hgs4) hkp3)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70]

set_option maxHeartbeats 20000000 in
theorem case_31_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 0*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - k 4*x 0^2*z0^2 + k 4*x 0^2 + k 5*x 0*x 1*z0 - k 5*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - k 4*x 0^2*z0^2 + k 4*x 0^2*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - k 4*x 0^2*z0^2 + k 4*x 0^2 + k 5*x 0*x 1*z0 - k 5*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - k 4*x 0^2*z0^2 + k 4*x 0^2*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 0*x 1*z0 + k 5*x 0*x 1) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos hs0 hkp0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp3)
  have t6 := (mul_pos (mul_pos hzp0 hs0) hkp4)
  linarith [t0, t1, t2, t3, t4, t5, t6]

set_option maxHeartbeats 20000000 in
theorem case_31_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp3 : 0 < ((k 3*x 0^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 0*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - k 4*x 0^2*z0^2 + k 4*x 0^2 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - k 4*x 0^2*z0^2 + k 4*x 0^2*z0 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - k 4*x 0^2*z0^2 + k 4*x 0^2 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - k 4*x 0^2*z0^2 + k 4*x 0^2*z0 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 4*x 0^2*z0^2 - k 4*x 0^2*z1 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((k 4*x 0^2*z0^2 - k 4*x 0^2*z1 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos hs0 hkp0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp3)
  have t6 := (mul_pos (mul_pos hzp0 hs0) hkp4)
  have t7 := (mul_pos (mul_pos hzp0 hs1) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7]

set_option maxHeartbeats 20000000 in
theorem case_31_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 0*x 1) : ℝ) := by have := hk 5; positivity
  have zN0 : ((k 5*x 0*x 1*z1 - k 5*x 0*x 1) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-k 5*x 0*x 1*z1 + k 5*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 4*x 0^2*z1 + k 4*x 0^2) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-k 5*x 0*x 1*z1 + k 5*x 0*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 4*x 0^2*z1 + k 4*x 0^2) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := hN1
  have t1 := mul_eq_zero_of_right ((1) : ℝ) zN0
  linarith [t0, t1]

theorem atmostone_31 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_31_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_31_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_31_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_31_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_31_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_31_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_31_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_31_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_32_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 2], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 2], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp3 : 0 < ((k 3*x 0^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1^2*z1^2 - 2*k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1^2*z0 + 2*k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1^2*z1^2 - 2*k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1^2*z0 + 2*k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2*z1 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2*z1 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((z0^2 - z1^2) : ℝ) 0 with hg4 | hg4 | hg4
  · have hgs4 : 0 < -1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos hzp1 hU0)
    have t1 := (mul_pos (mul_pos hzp0 hzp1) hU0)
    have t2 := (mul_pos (mul_pos hzp0 hs1) hU0)
    have t3 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hU0)
    have t4 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hU0)
    have t5 := (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hU0)
    have t6 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hU0)
    have t7 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs4) hU0)
    have t8 := (mul_pos (mul_pos (mul_pos hs1 hs1) hgs4) hU0)
    have t9 := (mul_pos hzp0 hN1)
    have t10 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp0) hP4b)
    have t11 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hP4b)
    have t12 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hP4b)
    have t13 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hP4b)
    have t14 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs4) hP4b)
    have t15 := (mul_pos (mul_pos (mul_pos hzp0 hgs4) hgs4) hP4b)
    have t16 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hP4b)
    have t17 := (mul_pos (mul_pos (mul_pos hs0 hs0) hgs4) hP4b)
    have t18 := (mul_pos (mul_pos (mul_pos hs0 hs1) hgs4) hP4b)
    have t19 := (mul_pos (mul_pos (mul_pos hs0 hgs4) hgs4) hP4b)
    have t20 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hP4b)
    have t21 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs4) hP4b)
    have t22 := (mul_pos hgs4 hkp0)
    have t23 := (mul_pos (mul_pos hzp0 hs1) hkp0)
    have t24 := (mul_pos (mul_pos hs1 hgs4) hkp0)
    have t25 := (mul_pos (mul_pos hgs4 hgs4) hkp0)
    have t26 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hkp0)
    have t27 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hkp0)
    have t28 := (mul_pos (mul_pos (mul_pos hs0 hs0) hgs4) hkp0)
    have t29 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hkp0)
    have t30 := (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hkp0)
    have t31 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hkp0)
    have t32 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs4) hkp0)
    have t33 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hkp1)
    have t34 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hkp1)
    have t35 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp1)
    have t36 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hkp3)
    have t37 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hkp3)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37]
  · have t0 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp1) hU0)
    have t1 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hU0)
    have t2 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hU0)
    have t3 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hU0)
    have t4 := (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hU0)
    have t5 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp1) hN1)
    have t6 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hN1)
    have t7 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hU1)
    have t8 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hU1)
    have t9 := (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hU1)
    have t10 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hU1)
    have t11 := (mul_pos (mul_pos hzp0 hs0) hkp0)
    have t12 := (mul_pos (mul_pos hs0 hzp1) hkp0)
    have t13 := (mul_pos (mul_pos hs0 hs1) hkp0)
    have t14 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hkp1)
    have t15 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hkp1)
    have t16 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hkp1)
    have t17 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hkp3)
    have t18 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hkp3)
    have t19 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hkp3)
    have t20 := mul_eq_zero_of_right ((k 0) : ℝ) hg4
    have t21 := mul_eq_zero_of_right ((k 4*x 0^2 - k 5*x 1^2) : ℝ) hg4
    have t22 := mul_eq_zero_of_right ((k 0*z0) : ℝ) hg4
    have t23 := mul_eq_zero_of_right ((k 1*x 0^2*z0) : ℝ) hg4
    have t24 := mul_eq_zero_of_right ((k 3*x 0^2*z0) : ℝ) hg4
    have t25 := mul_eq_zero_of_right ((k 4*x 0^2*z0 - k 5*x 1^2*z0) : ℝ) hg4
    have t26 := mul_eq_zero_of_right ((k 0*z1) : ℝ) hg4
    have t27 := mul_eq_zero_of_right ((k 4*x 0^2*z1 - k 5*x 1^2*z1) : ℝ) hg4
    have t28 := mul_eq_zero_of_right ((k 1*x 0^2*z0^2) : ℝ) hg4
    have t29 := mul_eq_zero_of_right ((k 3*x 0^2*z0^2) : ℝ) hg4
    have t30 := mul_eq_zero_of_right ((k 0*z0*z1) : ℝ) hg4
    have t31 := mul_eq_zero_of_right ((k 1*x 0^2*z0*z1) : ℝ) hg4
    have t32 := mul_eq_zero_of_right ((k 3*x 0^2*z0*z1) : ℝ) hg4
    have t33 := mul_eq_zero_of_right ((k 4*x 0^2*z0*z1 - k 5*x 1^2*z0*z1) : ℝ) hg4
    have t34 := mul_eq_zero_of_right ((k 4*x 0^2*z1^2 - k 5*x 1^2*z1^2) : ℝ) hg4
    have t35 := mul_eq_zero_of_right ((k 1*x 0^2*z0^2*z1) : ℝ) hg4
    have t36 := mul_eq_zero_of_right ((k 3*x 0^2*z0^2*z1) : ℝ) hg4
    have t37 := mul_eq_zero_of_right ((k 4*x 0^2*z0*z1^2 - k 5*x 1^2*z0*z1^2) : ℝ) hg4
    have t38 := mul_eq_zero_of_right ((k 4*x 0^2*z1^3 - k 5*x 1^2*z1^3) : ℝ) hg4
    have c0_4 := mul_eq_zero_of_right ((k 4*x 0^2*z0^2*z1) : ℝ) hg4
    have c1_4 := mul_eq_zero_of_right ((-k 4*x 0^2*z0^2*z1 + k 4*x 0^2*z0*z1) : ℝ) hg4
    have c2_4 := mul_eq_zero_of_right ((k 4*x 0^2*z0^2*z1 - k 4*x 0^2*z0^2 - k 4*x 0^2*z0*z1 + k 4*x 0^2*z0) : ℝ) hg4
    have c3_4 := mul_eq_zero_of_right ((k 4*x 0^2*z0^2*z1 - 2*k 4*x 0^2*z0*z1 + k 4*x 0^2*z1) : ℝ) hg4
    have c4_4 := mul_eq_zero_of_right ((-k 4*x 0^2*z1^3 + 3*k 4*x 0^2*z1^2 - 3*k 4*x 0^2*z1 + k 4*x 0^2) : ℝ) hg4
    have c5_4 := mul_eq_zero_of_right ((k 4*x 0^2*z0^2*z1) : ℝ) hg4
    have c6_4 := mul_eq_zero_of_right ((k 4*x 0^2*z0^3 - 2*k 4*x 0^2*z0^2 + k 4*x 0^2*z0) : ℝ) hg4
    have c7_4 := mul_eq_zero_of_right ((-k 4*x 0^2*z0^2*z1 + k 4*x 0^2*z0^2) : ℝ) hg4
    have c8_4 := mul_eq_zero_of_right ((k 4*x 0^2*z0^2*z1 - k 4*x 0^2*z0^2 - k 4*x 0^2*z0*z1 + k 4*x 0^2*z0) : ℝ) hg4
    have c9_4 := mul_eq_zero_of_right ((-k 4*x 0^2*z0*z1^2 + k 4*x 0^2*z0*z1) : ℝ) hg4
    have c10_4 := mul_eq_zero_of_right ((k 4*x 0^2*z1^3 - 2*k 4*x 0^2*z1^2 + k 4*x 0^2*z1) : ℝ) hg4
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, c0_4, c1_4, c2_4, c3_4, c4_4, c5_4, c6_4, c7_4, c8_4, c9_4, c10_4]
  · have hgs4 : 0 < 1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hU0)
    have t1 := (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hU0)
    have t2 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hU0)
    have t3 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp1) hs1) hU0)
    have t4 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hgs4) hU0)
    have t5 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hgs4) hU0)
    have t6 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs4) hgs4) hU0)
    have t7 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hgs4) hgs4) hgs4) hU0)
    have t8 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hgs4) hU0)
    have t9 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hgs4) hU0)
    have t10 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hgs4) hgs4) hU0)
    have t11 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hgs4) hU0)
    have t12 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hgs4) hgs4) hgs4) hU0)
    have t13 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hs1) hU0)
    have t14 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hgs4) hU0)
    have t15 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hgs4) hgs4) hU0)
    have t16 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs4) hN1)
    have t17 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hgs4) hN1)
    have t18 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs4) hgs4) hN1)
    have t19 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs4) hgs4) hN1)
    have t20 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hgs4) hN1)
    have t21 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hgs4) hgs4) hN1)
    have t22 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hgs4) hN1)
    have t23 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hgs4) hN1)
    have t24 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hU1)
    have t25 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hU1)
    have t26 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp0) hs1) hU1)
    have t27 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hzp1) hU1)
    have t28 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hs1) hU1)
    have t29 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hs1) hU1)
    have t30 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hgs4) hU1)
    have t31 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hgs4) hgs4) hgs4) hU1)
    have t32 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hzp1) hU1)
    have t33 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hgs4) hU1)
    have t34 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hgs4) hU1)
    have t35 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs4) hgs4) hU1)
    have t36 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hgs4) hgs4) hgs4) hU1)
    have t37 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hgs4) hgs4) hU1)
    have t38 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hgs4) hU1)
    have t39 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hgs4) hP4a)
    have t40 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp0) hgs4) hP4a)
    have t41 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hgs4) hP4a)
    have t42 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hgs4) hP4a)
    have t43 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs4) hgs4) hP4a)
    have t44 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hgs4) hP4a)
    have t45 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs4) hgs4) hP4a)
    have t46 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hgs4) hgs4) hP4a)
    have t47 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hgs4) hP4a)
    have t48 := (mul_pos (mul_pos hs0 hgs4) hP4b)
    have t49 := (mul_pos (mul_pos (mul_pos hs0 hgs4) hgs4) hP4b)
    have t50 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hgs4) hP4b)
    have t51 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hgs4) hgs4) hP4b)
    have t52 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs4) hgs4) hP4b)
    have t53 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hgs4) hP4b)
    have t54 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hgs4) hP4b)
    have t55 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hgs4) hP4b)
    have t56 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hs1) hkp0)
    have t57 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hs0) hkp0)
    have t58 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hs1) hkp0)
    have t59 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hzp1) hkp0)
    have t60 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hgs4) hkp0)
    have t61 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hgs4) hkp0)
    have t62 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hs0) hkp1)
    have t63 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hzp1) hkp1)
    have t64 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hgs4) hkp1)
    have t65 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hgs4) hkp1)
    have t66 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs4) hgs4) hkp1)
    have t67 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hzp1) hkp3)
    have t68 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hgs4) hkp3)
    have t69 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs4) hgs4) hkp3)
    have t70 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hzp1) hkp3)
    have t71 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hgs4) hkp3)
    have t72 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hgs4) hkp3)
    have t73 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hgs4) hkp3)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73]

set_option maxHeartbeats 20000000 in
theorem case_32_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 2], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 2], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1^2*z0 + 2*k 5*x 1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1^2*z0 + 2*k 5*x 1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos hs0 hkp0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp3)
  have t6 := (mul_pos (mul_pos hzp0 hs0) hkp4)
  have t7 := (mul_pos hs0 hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7]

set_option maxHeartbeats 20000000 in
theorem case_32_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 2], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 2], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp3 : 0 < ((k 3*x 0^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1^2*z1^2 - 2*k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1^2*z0 + 2*k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1^2*z1^2 - 2*k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1^2*z0 + 2*k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2*z1 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2*z1 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hN1)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hN1)
  have t2 := (mul_pos (mul_pos hs0 hs0) hN1)
  have t3 := (mul_pos hs0 hkp4)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp4)
  have t5 := (mul_pos hs1 hkp5)
  have t6 := (mul_pos (mul_pos hzp1 hs1) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6]

set_option maxHeartbeats 20000000 in
theorem case_32_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 2], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 2], ![2, 0]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have zN0 : ((2*k 5*x 1^2*z1^2 - 2*k 5*x 1^2) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-2*k 4*x 0^2*z1 + 2*k 4*x 0^2 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-2*k 4*x 0^2*z1 + 2*k 4*x 0^2 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := hN1
  have t1 := mul_eq_zero_of_right ((1) : ℝ) zN0
  linarith [t0, t1]

theorem atmostone_32 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 2], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 2], ![2, 0]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_32_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_32_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_32_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_32_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_32_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_32_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_32_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_32_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_33_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp3 : 0 < ((k 3*x 0^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((z0*z1 - z1^2) : ℝ) 0 with hg4 | hg4 | hg4
  · have hgs4 : 0 < -1 * ((z0*z1 - z1^2) : ℝ) := by linarith
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp0 hs1) hU0)
    have t1 := (mul_pos (mul_pos hs0 hs0) hU0)
    have t2 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hgs4) hU0)
    have t3 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hU0)
    have t4 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs4) hU0)
    have t5 := (mul_pos (mul_pos (mul_pos hs0 hs0) hgs4) hU0)
    have t6 := (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hU0)
    have t7 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hN1)
    have t8 := (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hU1)
    have t9 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hgs4) hP4b)
    have t10 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs4) hP4b)
    have t11 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hP4b)
    have t12 := (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hP4b)
    have t13 := (mul_pos (mul_pos hs0 hgs4) hkp0)
    have t14 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hkp0)
    have t15 := (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hkp0)
    have t16 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp1)
    have t17 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs4) hkp1)
    have t18 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp3)
    have t19 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs4) hkp3)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19]
  · have t0 := (mul_pos hzp1 hU0)
    have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t2 := (mul_pos (mul_pos hzp0 hs1) hU0)
    have t3 := (mul_pos (mul_pos hs0 hs0) hU0)
    have t4 := (mul_pos (mul_pos hs1 hs1) hU0)
    have t5 := (mul_pos (mul_pos hzp0 hs1) hN1)
    have t6 := (mul_pos (mul_pos hzp0 hzp0) hU1)
    have t7 := (mul_pos (mul_pos hzp0 hs0) hkp0)
    have t8 := (mul_pos (mul_pos hs0 hs0) hkp0)
    have t9 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    have t10 := (mul_pos (mul_pos hzp0 hs0) hkp3)
    have t11 := mul_eq_zero_of_right ((k 0) : ℝ) hg4
    have t12 := mul_eq_zero_of_right ((k 4*x 0*x 1 - k 5*x 1^2) : ℝ) hg4
    have t13 := mul_eq_zero_of_right ((k 0*z0) : ℝ) hg4
    have t14 := mul_eq_zero_of_right ((k 1*x 0^2*z0) : ℝ) hg4
    have t15 := mul_eq_zero_of_right ((k 3*x 0^2*z0) : ℝ) hg4
    have t16 := mul_eq_zero_of_right ((k 4*x 0*x 1*z0 - k 5*x 1^2*z0) : ℝ) hg4
    have t17 := mul_eq_zero_of_right ((k 1*x 0^2*z0^2) : ℝ) hg4
    have t18 := mul_eq_zero_of_right ((k 3*x 0^2*z0^2) : ℝ) hg4
    have t19 := mul_eq_zero_of_right ((k 4*x 0*x 1*z0*z1 - k 5*x 1^2*z0*z1) : ℝ) hg4
    have t20 := mul_eq_zero_of_right ((k 4*x 0*x 1*z1^2 - k 5*x 1^2*z1^2) : ℝ) hg4
    have c0_4 := mul_eq_zero_of_right ((k 4*x 0*x 1*z1) : ℝ) hg4
    have c1_4 := mul_eq_zero_of_right ((-k 4*x 0*x 1*z0^2 + k 4*x 0*x 1*z0) : ℝ) hg4
    have c2_4 := mul_eq_zero_of_right ((-k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0) : ℝ) hg4
    have c3_4 := mul_eq_zero_of_right ((k 4*x 0*x 1*z0^2 - 2*k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) hg4
    have c4_4 := mul_eq_zero_of_right ((k 4*x 0*x 1*z1^2 - 2*k 4*x 0*x 1*z1 + k 4*x 0*x 1) : ℝ) hg4
    have c5_4 := mul_eq_zero_of_right ((-k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0) : ℝ) hg4
    have c6_4 := mul_eq_zero_of_right ((k 4*x 0*x 1*z0^2) : ℝ) hg4
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, c0_4, c1_4, c2_4, c3_4, c4_4, c5_4, c6_4]
  · have hgs4 : 0 < 1 * ((z0*z1 - z1^2) : ℝ) := by linarith
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp0 hgs4) hU0)
    have t1 := (mul_pos (mul_pos hzp1 hs1) hU0)
    have t2 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hU0)
    have t3 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hzp1) hU0)
    have t4 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hgs4) hU0)
    have t5 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs4) hgs4) hU0)
    have t6 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hgs4) hU0)
    have t7 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs4) hgs4) hU0)
    have t8 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hgs4) hgs4) hgs4) hU0)
    have t9 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hgs4) hgs4) hU0)
    have t10 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hs1) hU0)
    have t11 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hgs4) hgs4) hgs4) hU0)
    have t12 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hzp1) hs1) hU0)
    have t13 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hgs4) hgs4) hU0)
    have t14 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hgs4) hU0)
    have t15 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hgs4) hgs4) hU0)
    have t16 := (mul_pos hgs4 hN1)
    have t17 := (mul_pos (mul_pos (mul_pos hs0 hs0) hgs4) hN1)
    have t18 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hgs4) hN1)
    have t19 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hgs4) hN1)
    have t20 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp1) hs1) hgs4) hN1)
    have t21 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hgs4) hgs4) hN1)
    have t22 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hgs4) hN1)
    have t23 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hgs4) hgs4) hgs4) hN1)
    have t24 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hgs4) hN1)
    have t25 := (mul_pos (mul_pos hzp1 hs1) hU1)
    have t26 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hzp1) hU1)
    have t27 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hgs4) hU1)
    have t28 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hgs4) hU1)
    have t29 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hgs4) hgs4) hgs4) hU1)
    have t30 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hs1) hU1)
    have t31 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs4) hgs4) hU1)
    have t32 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hzp1) hs1) hU1)
    have t33 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hgs4) hgs4) hU1)
    have t34 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hgs4) hU1)
    have t35 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp0) hgs4) hP4a)
    have t36 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp1) hgs4) hP4a)
    have t37 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hgs4) hgs4) hP4a)
    have t38 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hgs4) hP4a)
    have t39 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hgs4) hP4a)
    have t40 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hgs4) hgs4) hP4a)
    have t41 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs4) hgs4) hP4a)
    have t42 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hgs4) hP4a)
    have t43 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hzp1) hgs4) hP4a)
    have t44 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hgs4) hP4a)
    have t45 := (mul_pos (mul_pos (mul_pos hs0 hs0) hgs4) hP4b)
    have t46 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hgs4) hP4b)
    have t47 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hgs4) hP4b)
    have t48 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hgs4) hP4b)
    have t49 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs4) hgs4) hP4b)
    have t50 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hgs4) hgs4) hP4b)
    have t51 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hzp1) hgs4) hP4b)
    have t52 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hkp0)
    have t53 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hgs4) hkp0)
    have t54 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hgs4) hkp0)
    have t55 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hzp1) hkp0)
    have t56 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hzp1) hkp0)
    have t57 := (mul_pos (mul_pos (mul_pos hs0 hs1) hgs4) hkp1)
    have t58 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hgs4) hkp1)
    have t59 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hgs4) hkp1)
    have t60 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hgs4) hkp1)
    have t61 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hzp1) hkp1)
    have t62 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hgs4) hkp1)
    have t63 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hgs4) hkp3)
    have t64 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hzp1) hkp3)
    have t65 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hgs4) hkp3)
    have t66 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hgs4) hkp3)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66]

set_option maxHeartbeats 20000000 in
theorem case_33_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - k 5*x 1^2*z0 + k 5*x 1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - k 5*x 1^2*z0 + k 5*x 1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 4*x 0*x 1*z0 - k 4*x 0*x 1) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos hs0 hkp0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp3)
  have t6 := (mul_pos hs0 hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6]

set_option maxHeartbeats 20000000 in
theorem case_33_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp3 : 0 < ((k 3*x 0^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hs0) hN1)
  have t1 := (mul_pos (mul_pos hs0 hs0) hN1)
  have t2 := (mul_pos (mul_pos hzp0 hzp0) hU1)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hU1)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp4)
  have t5 := (mul_pos (mul_pos hs0 hs0) hkp4)
  have t6 := (mul_pos (mul_pos hzp0 hs1) hkp5)
  have t7 := (mul_pos (mul_pos hs0 hs1) hkp5)
  have t8 := (mul_pos (mul_pos hs1 hs1) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8]

set_option maxHeartbeats 20000000 in
theorem case_33_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have zN0 : ((-k 4*x 0*x 1*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((k 4*x 0*x 1*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 4*x 0*x 1*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := hN1
  have t1 := mul_eq_zero_of_right ((1) : ℝ) zN0
  linarith [t0, t1]

theorem atmostone_33 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 2], ![1, 1]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_33_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_33_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_33_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_33_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_33_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_33_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_33_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_33_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_35_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1*z1 - 2*k 5*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1*z1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1*z1 - 2*k 5*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1*z1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 1*z1 + k 5*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 1*z1 + k 5*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((-z0 + z1) : ℝ) 0 with hh0 | hh0 | hh0
  · have hhs0 : 0 < -1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos hs1 hU0)
    have t1 := (mul_pos (mul_pos hzp1 hhs0) hN1)
    have t2 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hhs0) hN1)
    have t3 := (mul_pos (mul_pos (mul_pos hs0 hs0) hhs0) hN1)
    have t4 := (mul_pos (mul_pos (mul_pos hzp1 hhs0) hhs0) hN1)
    have t5 := (mul_pos (mul_pos (mul_pos hs1 hs1) hhs0) hN1)
    have t6 := (mul_pos (mul_pos (mul_pos hhs0 hhs0) hhs0) hN1)
    have t7 := (mul_pos (mul_pos hs0 hs1) hU1)
    have t8 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hU1)
    have t9 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hU1)
    have t10 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hhs0) hU1)
    have t11 := (mul_pos (mul_pos hs0 hs0) hkp0)
    have t12 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hkp0)
    have t13 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hhs0) hkp0)
    have t14 := (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hkp0)
    have t15 := (mul_pos (mul_pos (mul_pos hs0 hhs0) hhs0) hkp0)
    have t16 := (mul_pos (mul_pos (mul_pos hs0 hs0) hhs0) hkp1)
    have t17 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hkp1)
    have t18 := (mul_pos (mul_pos (mul_pos hs0 hhs0) hhs0) hkp1)
    have t19 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hkp3)
    have t20 := (mul_pos (mul_pos (mul_pos hs1 hs1) hhs0) hkp3)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20]
  · have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
    have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
    have t3 := (mul_pos (mul_pos hzp0 hzp0) hU1)
    have t4 := (mul_pos (mul_pos hzp0 hs0) hU1)
    have t5 := (mul_pos (mul_pos hs0 hs0) hU1)
    have t6 := (mul_pos hs0 hkp0)
    have t7 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    have t8 := (mul_pos (mul_pos hzp0 hs0) hkp3)
    have t9 := mul_eq_zero_of_right ((k 2*x 0) : ℝ) hh0
    have t10 := mul_eq_zero_of_right ((k 3*x 0*x 1) : ℝ) hh0
    have t11 := mul_eq_zero_of_right ((k 4*x 0^2) : ℝ) hh0
    have t12 := mul_eq_zero_of_right ((k 5*x 1) : ℝ) hh0
    have t13 := mul_eq_zero_of_right ((k 3*x 0*x 1*z0) : ℝ) hh0
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13]
  · have hhs0 : 0 < 1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
    have t1 := (mul_pos (mul_pos hzp0 hs1) hU0)
    have t2 := (mul_pos (mul_pos hzp0 hhs0) hU0)
    have t3 := (mul_pos (mul_pos hs0 hhs0) hU0)
    have t4 := (mul_pos (mul_pos hs1 hs1) hU0)
    have t5 := (mul_pos (mul_pos hs1 hhs0) hU0)
    have t6 := (mul_pos (mul_pos hzp0 hs1) hkp0)
    have t7 := (mul_pos (mul_pos hzp0 hhs0) hkp0)
    have t8 := (mul_pos (mul_pos hs0 hs0) hkp0)
    have t9 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    have t10 := (mul_pos (mul_pos hzp0 hs1) hkp4)
    have t11 := (mul_pos (mul_pos hzp0 hhs0) hkp4)
    have t12 := (mul_pos hhs0 hkp5)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12]

set_option maxHeartbeats 20000000 in
theorem case_35_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0 + k 3*x 0*x 1 + k 4*x 0^2*z0^2 - k 4*x 0^2) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t1 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp0)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t6 := (mul_pos (mul_pos hs0 hs0) hkp1)
  have t7 := (mul_pos hs0 hkp4)
  have t8 := (mul_pos (mul_pos hzp0 hs0) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8]

set_option maxHeartbeats 20000000 in
theorem case_35_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1*z1 - 2*k 5*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1*z1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1*z1 - 2*k 5*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1*z1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 1*z1 + k 5*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 1*z1 + k 5*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t1 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp0)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t6 := (mul_pos (mul_pos hs0 hs0) hkp1)
  have t7 := (mul_pos hs0 hkp4)
  have t8 := (mul_pos hs1 hkp5)
  have t9 := (mul_pos (mul_pos hzp0 hs0) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]

set_option maxHeartbeats 20000000 in
theorem case_35_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have zN0 : ((2*k 5*x 1*z1 - 2*k 5*x 1) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-k 3*x 0*x 1*z1 + k 3*x 0*x 1 - k 5*x 1*z1 + k 5*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 2*x 0*z1 + k 2*x 0 - k 4*x 0^2*z1 + k 4*x 0^2) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-k 3*x 0*x 1*z1 + k 3*x 0*x 1 - k 5*x 1*z1 + k 5*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 2*x 0*z1 + k 2*x 0 - k 4*x 0^2*z1 + k 4*x 0^2) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := hU1
  have t1 := (mul_pos hs1 hkp2)
  have t2 := (mul_pos hs1 hkp4)
  linarith [t0, t1, t2]

theorem atmostone_35 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![2, 0]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_35_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_35_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_35_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_35_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_35_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_35_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_35_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_35_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_36_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![1, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![1, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1*z1 - k 5*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1*z0 + k 5*x 1*z1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1*z1 - k 5*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1*z0 + k 5*x 1*z1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((-z0 + z1) : ℝ) 0 with hh0 | hh0 | hh0
  · have hhs0 : 0 < -1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos hhs0 hN1)
    have t1 := (mul_pos (mul_pos hs0 hs0) hU1)
    have t2 := (mul_pos (mul_pos hs0 hzp1) hU1)
    have t3 := (mul_pos (mul_pos hs0 hhs0) hU1)
    have t4 := (mul_pos (mul_pos hzp1 hzp1) hU1)
    have t5 := (mul_pos (mul_pos hzp1 hhs0) hU1)
    have t6 := (mul_pos (mul_pos hzp1 hhs0) hkp2)
    have t7 := (mul_pos (mul_pos hs0 hzp1) hkp3)
    have t8 := (mul_pos (mul_pos hs1 hhs0) hkp3)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8]
  · have t0 := (mul_pos (mul_pos hzp0 hzp0) hU1)
    have t1 := (mul_pos (mul_pos hzp0 hs0) hU1)
    have t2 := (mul_pos (mul_pos hs0 hs0) hU1)
    have t3 := (mul_pos (mul_pos hzp0 hs0) hkp3)
    have t4 := mul_eq_zero_of_right ((k 2*x 0) : ℝ) hh0
    have t5 := mul_eq_zero_of_right ((k 3*x 0*x 1) : ℝ) hh0
    have t6 := mul_eq_zero_of_right ((k 3*x 0*x 1*z0) : ℝ) hh0
    linarith [t0, t1, t2, t3, t4, t5, t6]
  · have hhs0 : 0 < 1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
    have t1 := (mul_pos (mul_pos hzp0 hhs0) hU0)
    have t2 := (mul_pos (mul_pos hs0 hzp1) hU0)
    have t3 := (mul_pos (mul_pos hzp1 hs1) hU0)
    have t4 := (mul_pos (mul_pos hs1 hs1) hU0)
    have t5 := (mul_pos hhs0 hkp0)
    have t6 := (mul_pos (mul_pos hzp0 hs1) hkp0)
    have t7 := (mul_pos (mul_pos hs0 hs1) hkp0)
    have t8 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    have t9 := (mul_pos (mul_pos hzp0 hs1) hkp4)
    have t10 := (mul_pos (mul_pos hzp0 hhs0) hkp5)
    have t11 := (mul_pos (mul_pos hs0 hhs0) hkp5)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11]

set_option maxHeartbeats 20000000 in
theorem case_36_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![1, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![1, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 5*x 1*z0 + k 5*x 1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 5*x 1*z0 + k 5*x 1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0 + k 3*x 0*x 1) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t1 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp0)
  have t5 := (mul_pos hs0 hkp1)
  have t6 := (mul_pos (mul_pos hs0 hs0) hkp4)
  have t7 := (mul_pos (mul_pos hzp0 hs0) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7]

set_option maxHeartbeats 20000000 in
theorem case_36_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![1, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![1, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1*z1 - k 5*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1*z0 + k 5*x 1*z1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1*z1 - k 5*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1*z0 + k 5*x 1*z1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((-z0*z1 + 1) : ℝ) 0 with hh0 | hh0 | hh0
  · have hhs0 : 0 < -1 * ((-z0*z1 + 1) : ℝ) := by linarith
    have t0 := (mul_pos hzp0 hN1)
    have t1 := (mul_pos hs0 hN1)
    have t2 := (mul_pos hs0 hkp2)
    have t3 := (mul_pos hhs0 hkp3)
    linarith [t0, t1, t2, t3]
  · have t0 := (mul_pos hzp0 hN1)
    have t1 := (mul_pos hs0 hN1)
    have t2 := (mul_pos hs1 hN1)
    have t3 := (mul_pos hs1 hkp2)
    have t4 := mul_eq_zero_of_right ((k 2*x 0) : ℝ) hh0
    have t5 := mul_eq_zero_of_right ((k 3*x 0*x 1*z1) : ℝ) hh0
    linarith [t0, t1, t2, t3, t4, t5]
  · have hhs0 : 0 < 1 * ((-z0*z1 + 1) : ℝ) := by linarith
    have t0 := (mul_pos (mul_pos hzp0 hzp0) hN0)
    have t1 := (mul_pos (mul_pos hzp0 hs0) hN0)
    have t2 := (mul_pos (mul_pos hzp0 hs1) hN0)
    have t3 := (mul_pos (mul_pos hzp0 hhs0) hN0)
    have t4 := (mul_pos (mul_pos hs0 hs1) hN0)
    have t5 := (mul_pos (mul_pos hs0 hhs0) hN0)
    have t6 := (mul_pos (mul_pos hzp0 hs1) hkp1)
    have t7 := (mul_pos (mul_pos hzp0 hhs0) hkp1)
    have t8 := (mul_pos (mul_pos hs0 hzp1) hkp1)
    have t9 := (mul_pos hhs0 hkp4)
    have t10 := (mul_pos (mul_pos hs1 hhs0) hkp4)
    have t11 := (mul_pos hs1 hkp5)
    have t12 := (mul_pos (mul_pos hs1 hs1) hkp5)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12]

set_option maxHeartbeats 20000000 in
theorem case_36_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![1, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![1, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![1, 1]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have zN0 : ((-k 4*x 0*x 1*z1 + k 4*x 0*x 1 + k 5*x 1*z1 - k 5*x 1) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-k 3*x 0*x 1*z1 + k 3*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 2*x 0*z1 + k 2*x 0) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-k 3*x 0*x 1*z1 + k 3*x 0*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 2*x 0*z1 + k 2*x 0) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := hU1
  have t1 := (mul_pos hs1 hkp2)
  linarith [t0, t1]

theorem atmostone_36 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![1, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![1, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![1, 1]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_36_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_36_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_36_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_36_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_36_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_36_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_36_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_36_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_37_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos hs0 hkp0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  linarith [t0, t1, t2, t3, t4]

set_option maxHeartbeats 20000000 in
theorem case_37_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0 + k 3*x 0*x 1) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos hs0 hkp0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  linarith [t0, t1, t2, t3, t4]

set_option maxHeartbeats 20000000 in
theorem case_37_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < 1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos hs0 hkp0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  linarith [t0, t1, t2, t3, t4]

set_option maxHeartbeats 20000000 in
theorem case_37_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have zN0 : ((0) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-k 3*x 0*x 1*z1 + k 3*x 0*x 1 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 2*x 0*z1 + k 2*x 0 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-k 3*x 0*x 1*z1 + k 3*x 0*x 1 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 2*x 0*z1 + k 2*x 0 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp1 hzp1) hU1)
  have t1 := (mul_pos (mul_pos hzp1 hs1) hU1)
  have t2 := (mul_pos (mul_pos hs1 hs1) hU1)
  have t3 := (mul_pos (mul_pos hzp1 hs1) hkp2)
  have t4 := (mul_pos (mul_pos hs1 hs1) hkp2)
  have t5 := (mul_pos (mul_pos hzp1 hs1) hkp5)
  linarith [t0, t1, t2, t3, t4, t5]

theorem atmostone_37 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 2], ![0, 1]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_37_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_37_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_37_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_37_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_37_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_37_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_37_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_37_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_41_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 + k 3*x 1^2*z1^2 - k 3*x 1^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1*z1 - 2*k 5*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1^2*z0 + k 3*x 1^2*z1^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1*z1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 + k 3*x 1^2*z1^2 - k 3*x 1^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1*z1 - 2*k 5*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1^2*z0 + k 3*x 1^2*z1^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1*z1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((2*k 2*x 0*z0 - 2*k 2*x 0 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 1*z1 + k 5*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((2*k 2*x 0*z0 - 2*k 2*x 0*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((2*k 2*x 0*z0 - 2*k 2*x 0 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 1*z1 + k 5*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((2*k 2*x 0*z0 - 2*k 2*x 0*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((-z0 + z1) : ℝ) 0 with hh0 | hh0 | hh0
  · have hhs0 : 0 < -1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos (mul_pos hzp1 hhs0) hU0)
    have t1 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hU0)
    have t2 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hhs0) hU0)
    have t3 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hU0)
    have t4 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hU0)
    have t5 := (mul_pos (mul_pos (mul_pos hs0 hhs0) hhs0) hU0)
    have t6 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hU0)
    have t7 := (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hU0)
    have t8 := (mul_pos (mul_pos (mul_pos hs1 hhs0) hhs0) hU0)
    have t9 := (mul_pos hhs0 hN1)
    have t10 := (mul_pos (mul_pos hzp0 hs0) hU1)
    have t11 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hU1)
    have t12 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hU1)
    have t13 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hkp0)
    have t14 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp0)
    have t15 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hkp0)
    have t16 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hhs0) hkp0)
    have t17 := (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hkp0)
    have t18 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp1)
    have t19 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp3)
    have t20 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hhs0) hkp3)
    have t21 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hhs0) hkp3)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21]
  · have t0 := (mul_pos hzp0 hU0)
    have t1 := (mul_pos (mul_pos hzp1 hs1) hU0)
    have t2 := (mul_pos (mul_pos hs1 hs1) hU0)
    have t3 := (mul_pos hzp0 hU1)
    have t4 := (mul_pos (mul_pos hzp1 hs1) hU1)
    have t5 := (mul_pos (mul_pos hs1 hs1) hU1)
    have t6 := (mul_pos hs0 hkp0)
    have t7 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    have t8 := (mul_pos (mul_pos hzp0 hs0) hkp3)
    have t9 := mul_eq_zero_of_right ((k 0) : ℝ) hh0
    have t10 := mul_eq_zero_of_right ((k 2*x 0) : ℝ) hh0
    have t11 := mul_eq_zero_of_right ((k 3*x 1^2) : ℝ) hh0
    have t12 := mul_eq_zero_of_right ((k 4*x 0^2) : ℝ) hh0
    have t13 := mul_eq_zero_of_right ((k 5*x 1) : ℝ) hh0
    have t14 := mul_eq_zero_of_right ((k 0*z0) : ℝ) hh0
    have t15 := mul_eq_zero_of_right ((k 1*x 0^2*z0) : ℝ) hh0
    have t16 := mul_eq_zero_of_right ((k 2*x 0*z0) : ℝ) hh0
    have t17 := mul_eq_zero_of_right ((k 3*x 1^2*z0) : ℝ) hh0
    have t18 := mul_eq_zero_of_right ((k 4*x 0^2*z0) : ℝ) hh0
    have t19 := mul_eq_zero_of_right ((k 5*x 1*z0) : ℝ) hh0
    have t20 := mul_eq_zero_of_right ((k 2*x 0*z1) : ℝ) hh0
    have t21 := mul_eq_zero_of_right ((k 3*x 1^2*z1) : ℝ) hh0
    have t22 := mul_eq_zero_of_right ((k 4*x 0^2*z1) : ℝ) hh0
    have t23 := mul_eq_zero_of_right ((k 5*x 1*z1) : ℝ) hh0
    have t24 := mul_eq_zero_of_right ((k 1*x 0^2*z0^2) : ℝ) hh0
    have t25 := mul_eq_zero_of_right ((k 3*x 1^2*z1^2) : ℝ) hh0
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25]
  · have hhs0 : 0 < 1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos (mul_pos hs1 hhs0) hN0)
    have t1 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hhs0) hN0)
    have t2 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hhs0) hN0)
    have t3 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hhs0) hN0)
    have t4 := (mul_pos (mul_pos (mul_pos hs1 hhs0) hhs0) hN0)
    have t5 := (mul_pos (mul_pos (mul_pos hhs0 hhs0) hhs0) hN0)
    have t6 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hU0)
    have t7 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hU0)
    have t8 := (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hU0)
    have t9 := (mul_pos (mul_pos (mul_pos hs1 hs1) hhs0) hU0)
    have t10 := (mul_pos (mul_pos (mul_pos hs1 hhs0) hhs0) hU0)
    have t11 := (mul_pos hs1 hU1)
    have t12 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hhs0) hU1)
    have t13 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hU1)
    have t14 := (mul_pos (mul_pos (mul_pos hzp0 hhs0) hhs0) hU1)
    have t15 := (mul_pos (mul_pos (mul_pos hs0 hs0) hhs0) hU1)
    have t16 := (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hU1)
    have t17 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hU1)
    have t18 := (mul_pos (mul_pos (mul_pos hs1 hs1) hhs0) hU1)
    have t19 := (mul_pos (mul_pos hs0 hs1) hkp0)
    have t20 := (mul_pos (mul_pos hs1 hhs0) hkp1)
    have t21 := (mul_pos (mul_pos hhs0 hhs0) hkp1)
    have t22 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hkp1)
    have t23 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp4)
    have t24 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hhs0) hkp4)
    have t25 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hhs0) hkp4)
    have t26 := (mul_pos (mul_pos (mul_pos hs0 hs1) hhs0) hkp4)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26]

set_option maxHeartbeats 20000000 in
theorem case_41_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1^2*z0 + k 3*x 1^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1^2*z0 + k 3*x 1^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((2*k 2*x 0*z0 - 2*k 2*x 0 + k 4*x 0^2*z0^2 - k 4*x 0^2) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t1 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp0)
  have t5 := (mul_pos hs0 hkp1)
  have t6 := (mul_pos (mul_pos hs0 hs0) hkp2)
  have t7 := (mul_pos (mul_pos hzp0 hs0) hkp3)
  have t8 := (mul_pos hs0 hkp4)
  have t9 := (mul_pos (mul_pos hzp0 hs0) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]

set_option maxHeartbeats 20000000 in
theorem case_41_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 + k 3*x 1^2*z1^2 - k 3*x 1^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1*z1 - 2*k 5*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1^2*z0 + k 3*x 1^2*z1^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1*z1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 + k 3*x 1^2*z1^2 - k 3*x 1^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1*z1 - 2*k 5*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1^2*z0 + k 3*x 1^2*z1^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1*z1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((2*k 2*x 0*z0 - 2*k 2*x 0 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 1*z1 + k 5*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((2*k 2*x 0*z0 - 2*k 2*x 0*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((2*k 2*x 0*z0 - 2*k 2*x 0 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 1*z1 + k 5*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((2*k 2*x 0*z0 - 2*k 2*x 0*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t1 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp0)
  have t5 := (mul_pos hs0 hkp1)
  have t6 := (mul_pos (mul_pos hs0 hs0) hkp2)
  have t7 := (mul_pos (mul_pos hzp0 hs0) hkp3)
  have t8 := (mul_pos (mul_pos hzp0 hs1) hkp3)
  have t9 := (mul_pos (mul_pos hs0 hs1) hkp3)
  have t10 := (mul_pos (mul_pos hs1 hs1) hkp3)
  have t11 := (mul_pos hs0 hkp4)
  have t12 := (mul_pos hs1 hkp5)
  have t13 := (mul_pos (mul_pos hzp0 hs0) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13]

set_option maxHeartbeats 20000000 in
theorem case_41_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have zN0 : ((k 3*x 1^2*z1^2 - k 3*x 1^2 + 2*k 5*x 1*z1 - 2*k 5*x 1) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 - k 5*x 1*z1 + k 5*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-2*k 2*x 0*z1 + 2*k 2*x 0 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 4*x 0^2*z1 + k 4*x 0^2) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 - k 5*x 1*z1 + k 5*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-2*k 2*x 0*z1 + 2*k 2*x 0 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 4*x 0^2*z1 + k 4*x 0^2) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp1 hzp1) hN1)
  have t1 := (mul_pos (mul_pos hzp1 hs1) hN1)
  have t2 := (mul_pos (mul_pos hs1 hs1) hN1)
  have t3 := (mul_pos hs1 hkp3)
  have t4 := (mul_pos (mul_pos hzp1 hs1) hkp3)
  have t5 := mul_eq_zero_of_right ((1) : ℝ) zN0
  linarith [t0, t1, t2, t3, t4, t5]

theorem atmostone_41 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 1], ![2, 0]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_41_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_41_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_41_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_41_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_41_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_41_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_41_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_41_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_42_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![1, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 1], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![1, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 1], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 + k 3*x 1^2*z1^2 - k 3*x 1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1*z1 - k 5*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1^2*z0 + k 3*x 1^2*z1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1*z0 + k 5*x 1*z1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 + k 3*x 1^2*z1^2 - k 3*x 1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1*z1 - k 5*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1^2*z0 + k 3*x 1^2*z1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1*z0 + k 5*x 1*z1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((2*k 2*x 0*z0 - 2*k 2*x 0 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((2*k 2*x 0*z0 - 2*k 2*x 0*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((2*k 2*x 0*z0 - 2*k 2*x 0 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((2*k 2*x 0*z0 - 2*k 2*x 0*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((-z0 + z1) : ℝ) 0 with hh0 | hh0 | hh0
  · have hhs0 : 0 < -1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos (mul_pos hzp1 hzp1) hU1)
    have t1 := (mul_pos (mul_pos hzp1 hs1) hU1)
    have t2 := (mul_pos (mul_pos hs1 hs1) hU1)
    have t3 := (mul_pos (mul_pos hzp0 hhs0) hkp2)
    have t4 := (mul_pos (mul_pos hs0 hhs0) hkp2)
    have t5 := (mul_pos (mul_pos hs0 hzp1) hkp3)
    have t6 := (mul_pos (mul_pos hzp1 hhs0) hkp3)
    linarith [t0, t1, t2, t3, t4, t5, t6]
  · have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
    have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
    have t3 := (mul_pos (mul_pos hzp0 hzp0) hU1)
    have t4 := (mul_pos (mul_pos hzp0 hs0) hU1)
    have t5 := (mul_pos (mul_pos hs0 hs0) hU1)
    have t6 := (mul_pos hs0 hkp0)
    have t7 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    have t8 := (mul_pos (mul_pos hzp0 hs0) hkp4)
    have t9 := mul_eq_zero_of_right ((k 2*x 0) : ℝ) hh0
    have t10 := mul_eq_zero_of_right ((k 3*x 1^2) : ℝ) hh0
    have t11 := mul_eq_zero_of_right ((k 5*x 1) : ℝ) hh0
    have t12 := mul_eq_zero_of_right ((k 4*x 0*x 1*z0) : ℝ) hh0
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12]
  · have hhs0 : 0 < 1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos hhs0 hN0)
    have t1 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hU0)
    have t2 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hU0)
    have t3 := (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hU0)
    have t4 := (mul_pos (mul_pos hs0 hs0) hU1)
    have t5 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hU1)
    have t6 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hhs0) hU1)
    have t7 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hU1)
    have t8 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hhs0) hU1)
    have t9 := (mul_pos (mul_pos hs0 hs1) hkp0)
    have t10 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp1)
    have t11 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hhs0) hkp1)
    have t12 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hhs0) hkp1)
    have t13 := (mul_pos (mul_pos (mul_pos hs0 hs1) hhs0) hkp1)
    have t14 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp4)
    have t15 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hhs0) hkp4)
    have t16 := (mul_pos (mul_pos (mul_pos hs0 hs1) hhs0) hkp4)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16]

set_option maxHeartbeats 20000000 in
theorem case_42_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![1, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 1], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![1, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 1], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 - k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1^2*z0 + k 3*x 1^2 - k 5*x 1*z0 + k 5*x 1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 - k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1^2*z0 + k 3*x 1^2 - k 5*x 1*z0 + k 5*x 1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((2*k 2*x 0*z0 - 2*k 2*x 0) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hN0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t3 := (mul_pos hs0 hkp1)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp4)
  have t6 := (mul_pos (mul_pos hs0 hs0) hkp4)
  have t7 := mul_eq_zero_of_right ((1) : ℝ) zN1
  linarith [t0, t1, t2, t3, t4, t5, t6, t7]

set_option maxHeartbeats 20000000 in
theorem case_42_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![1, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 1], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![1, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 1], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 + k 3*x 1^2*z1^2 - k 3*x 1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1*z1 - k 5*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1^2*z0 + k 3*x 1^2*z1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1*z0 + k 5*x 1*z1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 + k 3*x 1^2*z1^2 - k 3*x 1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1*z1 - k 5*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1^2*z0 + k 3*x 1^2*z1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1*z0 + k 5*x 1*z1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((2*k 2*x 0*z0 - 2*k 2*x 0 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((2*k 2*x 0*z0 - 2*k 2*x 0*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((2*k 2*x 0*z0 - 2*k 2*x 0 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((2*k 2*x 0*z0 - 2*k 2*x 0*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hN1)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hN1)
  have t2 := (mul_pos (mul_pos hs0 hs0) hN1)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp2)
  have t4 := (mul_pos (mul_pos hs0 hs0) hkp2)
  have t5 := (mul_pos hs1 hkp3)
  have t6 := (mul_pos (mul_pos hs1 hs1) hkp3)
  linarith [t0, t1, t2, t3, t4, t5, t6]

set_option maxHeartbeats 20000000 in
theorem case_42_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![1, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 1], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![1, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 1], ![1, 1]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have zN0 : ((k 3*x 1^2*z1^2 - k 3*x 1^2 - k 4*x 0*x 1*z1 + k 4*x 0*x 1 + k 5*x 1*z1 - k 5*x 1) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-2*k 2*x 0*z1 + 2*k 2*x 0 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-2*k 2*x 0*z1 + 2*k 2*x 0 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp1 hzp1) hU1)
  have t1 := (mul_pos (mul_pos hzp1 hs1) hU1)
  have t2 := (mul_pos (mul_pos hs1 hs1) hU1)
  have t3 := (mul_pos hs1 hkp2)
  have t4 := (mul_pos (mul_pos hzp1 hs1) hkp3)
  linarith [t0, t1, t2, t3, t4]

theorem atmostone_42 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![1, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 1], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 2], ![1, 1], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0], ![0, 1], ![1, 1]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_42_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_42_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_42_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_42_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_42_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_42_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_42_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_42_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

end CSTR.Cert2_3
