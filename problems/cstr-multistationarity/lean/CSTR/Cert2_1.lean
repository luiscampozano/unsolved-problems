import CSTR.Injective

/-!
# At most one positive steady state: two-species three-reaction networks

Certificates of infeasibility found by linear programming and checked here by the kernel
(scripts/lean_certs2.py). No SMT solver is trusted.
-/

namespace CSTR.Cert2_1

open CSTR.Inj
set_option maxHeartbeats 20000000 in
theorem case_8_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![1, 1], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0], ![1, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![1, 1], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0], ![1, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp2 : 0 < ((k 2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 0*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 - k 4*x 0^2*z0^2 + k 4*x 0^2 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*z0 + k 2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z0 - k 4*x 0^2*z0^2 + k 4*x 0^2*z0 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 - k 4*x 0^2*z0^2 + k 4*x 0^2 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*z0 + k 2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z0 - k 4*x 0^2*z0^2 + k 4*x 0^2*z0 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((-k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 2*z1 + k 2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 2*z1 + k 2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t1 := (mul_pos (mul_pos hzp0 hzp1) hN0)
  have t2 := (mul_pos (mul_pos hzp0 hs1) hN0)
  have t3 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t4 := (mul_pos (mul_pos hzp1 hzp1) hN1)
  have t5 := (mul_pos (mul_pos hzp1 hs1) hN1)
  have t6 := (mul_pos (mul_pos hs1 hs1) hN1)
  have t7 := (mul_pos hs0 hkp1)
  have t8 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t9 := (mul_pos hs0 hkp3)
  have t10 := (mul_pos (mul_pos hzp0 hs1) hkp3)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]

set_option maxHeartbeats 20000000 in
theorem case_8_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![1, 1], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0], ![1, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![1, 1], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0], ![1, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 0*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 3*x 0*x 1*z0 + k 3*x 0*x 1 - k 4*x 0^2*z0^2 + k 4*x 0^2 + k 5*x 0*x 1*z0 - k 5*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*z0 + k 2 - k 4*x 0^2*z0^2 + k 4*x 0^2*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 3*x 0*x 1*z0 + k 3*x 0*x 1 - k 4*x 0^2*z0^2 + k 4*x 0^2 + k 5*x 0*x 1*z0 - k 5*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*z0 + k 2 - k 4*x 0^2*z0^2 + k 4*x 0^2*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((-k 3*x 0*x 1*z0 + k 3*x 0*x 1 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 0*x 1*z0 + k 5*x 0*x 1) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hN0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t4 := (mul_pos (mul_pos hs0 hs0) hkp1)
  have t5 := (mul_pos hs0 hkp3)
  have t6 := mul_eq_zero_of_right ((1) : ℝ) zN1
  linarith [t0, t1, t2, t3, t4, t5, t6]

set_option maxHeartbeats 20000000 in
theorem case_8_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![1, 1], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0], ![1, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![1, 1], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0], ![1, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp2 : 0 < ((k 2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 0*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 - k 4*x 0^2*z0^2 + k 4*x 0^2 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*z0 + k 2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z0 - k 4*x 0^2*z0^2 + k 4*x 0^2*z0 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 - k 4*x 0^2*z0^2 + k 4*x 0^2 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*z0 + k 2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z0 - k 4*x 0^2*z0^2 + k 4*x 0^2*z0 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((-k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 2*z1 + k 2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((-k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((-k 2*z1 + k 2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((-z0*z1 + 1) : ℝ) 0 with hg2 | hg2 | hg2
  · have hgs2 : 0 < -1 * ((-z0*z1 + 1) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos (mul_pos hzp0 hs0) hN1)
    have t1 := (mul_pos (mul_pos hs0 hs0) hN1)
    have t2 := (mul_pos (mul_pos hs0 hs1) hN1)
    have t3 := (mul_pos (mul_pos hzp0 hgs2) hU1)
    have t4 := (mul_pos (mul_pos hs0 hgs2) hU1)
    have t5 := (mul_pos (mul_pos hzp0 hgs2) hP2a)
    have t6 := (mul_pos (mul_pos hs0 hzp1) hP2a)
    have t7 := (mul_pos (mul_pos hs0 hgs2) hP2a)
    have t8 := (mul_pos (mul_pos hs0 hs0) hkp4)
    have t9 := (mul_pos (mul_pos hs0 hs1) hkp4)
    have t10 := (mul_pos (mul_pos hs0 hgs2) hkp4)
    have t11 := (mul_pos (mul_pos hs1 hgs2) hkp4)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11]
  · have t0 := hN0
    have t1 := (mul_pos hs1 hN0)
    have t2 := (mul_pos hs0 hkp1)
    have t3 := (mul_pos hs1 hkp1)
    have t4 := (mul_pos hs0 hkp4)
    have t5 := (mul_pos hs1 hkp4)
    have t6 := mul_eq_zero_of_right ((k 1*x 0^2*z0) : ℝ) hg2
    have t7 := mul_eq_zero_of_right ((k 4*x 0^2*z0) : ℝ) hg2
    have t8 := mul_eq_zero_of_right ((k 5*x 0*x 1*z1) : ℝ) hg2
    have t9 := mul_eq_zero_of_right ((k 2*z1 - k 3*x 0*x 1*z1) : ℝ) hg2
    have c0_2 := mul_eq_zero_of_right ((k 2) : ℝ) hg2
    have c1_2 := mul_eq_zero_of_right ((k 2*z1 - k 2) : ℝ) hg2
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, c0_2, c1_2]
  · have hgs2 : 0 < 1 * ((-z0*z1 + 1) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos (mul_pos hzp0 hs1) hN0)
    have t1 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hN0)
    have t2 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hgs2) hU0)
    have t3 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hU0)
    have t4 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs2) hU0)
    have t5 := (mul_pos (mul_pos (mul_pos hzp0 hgs2) hgs2) hU0)
    have t6 := (mul_pos (mul_pos (mul_pos hs0 hs1) hgs2) hU0)
    have t7 := (mul_pos (mul_pos (mul_pos hs0 hgs2) hgs2) hU0)
    have t8 := (mul_pos hs1 hP2a)
    have t9 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hP2a)
    have t10 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hP2a)
    have t11 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hP2a)
    have t12 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hP2a)
    have t13 := (mul_pos (mul_pos (mul_pos hzp0 hzp1) hgs2) hP2a)
    have t14 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hP2a)
    have t15 := (mul_pos (mul_pos (mul_pos hs0 hs0) hgs2) hP2a)
    have t16 := (mul_pos (mul_pos (mul_pos hs0 hs1) hgs2) hP2a)
    have t17 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs2) hkp0)
    have t18 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp1)
    have t19 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hkp1)
    have t20 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hkp1)
    have t21 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs2) hkp1)
    have t22 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp4)
    have t23 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hkp4)
    have t24 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hkp4)
    have t25 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs2) hkp4)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25]

set_option maxHeartbeats 20000000 in
theorem case_8_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![1, 1], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0], ![1, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![1, 1], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0], ![1, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 0*x 1) : ℝ) := by have := hk 5; positivity
  have zN0 : ((-k 3*x 0*x 1*z1 + k 3*x 0*x 1 + k 5*x 0*x 1*z1 - k 5*x 0*x 1) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-k 3*x 0*x 1*z1 + k 3*x 0*x 1 - k 5*x 0*x 1*z1 + k 5*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 2*z1 + k 2 - k 4*x 0^2*z1 + k 4*x 0^2) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-k 3*x 0*x 1*z1 + k 3*x 0*x 1 - k 5*x 0*x 1*z1 + k 5*x 0*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 2*z1 + k 2 - k 4*x 0^2*z1 + k 4*x 0^2) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := hU1
  have t1 := (mul_pos hs1 hkp2)
  have t2 := (mul_pos hs1 hkp4)
  linarith [t0, t1, t2]

theorem atmostone_8 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![1, 1], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0], ![1, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![1, 1], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0], ![1, 1], ![2, 0]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_8_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_8_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_8_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_8_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_8_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_8_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_8_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_8_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_10_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp2 : 0 < ((k 2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*z0 + k 2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*z0 + k 2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((-k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 2*z1 + k 2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 2*z1 + k 2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hN0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t3 := (mul_pos (mul_pos hzp1 hzp1) hN1)
  have t4 := (mul_pos (mul_pos hzp1 hs1) hN1)
  have t5 := (mul_pos (mul_pos hs1 hs1) hN1)
  have t6 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t7 := (mul_pos (mul_pos hs0 hzp1) hkp1)
  have t8 := (mul_pos (mul_pos hs0 hs1) hkp1)
  have t9 := (mul_pos (mul_pos hzp0 hs0) hkp3)
  have t10 := (mul_pos (mul_pos hzp0 hs1) hkp3)
  have t11 := (mul_pos (mul_pos hs0 hs0) hkp3)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11]

set_option maxHeartbeats 20000000 in
theorem case_10_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 3*x 0*x 1*z0 + k 3*x 0*x 1 - k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*z0 + k 2 - k 5*x 1^2*z0 + k 5*x 1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 3*x 0*x 1*z0 + k 3*x 0*x 1 - k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*z0 + k 2 - k 5*x 1^2*z0 + k 5*x 1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((-k 3*x 0*x 1*z0 + k 3*x 0*x 1 + k 4*x 0*x 1*z0 - k 4*x 0*x 1) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t1 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp0)
  have t5 := (mul_pos hs0 hkp1)
  have t6 := (mul_pos (mul_pos hzp0 hs0) hkp2)
  have t7 := (mul_pos (mul_pos hs0 hs0) hkp3)
  have t8 := (mul_pos (mul_pos hzp0 hs0) hkp5)
  have t9 := mul_eq_zero_of_right ((1) : ℝ) zN1
  have t10 := mul_eq_zero_of_right ((z0) : ℝ) zN1
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]

set_option maxHeartbeats 20000000 in
theorem case_10_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp2 : 0 < ((k 2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*z0 + k 2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 2*z0 + k 2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((-k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 2*z1 + k 2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((-k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((-k 2*z1 + k 2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((-z0*z1 + 1) : ℝ) 0 with hg2 | hg2 | hg2
  · have hgs2 : 0 < -1 * ((-z0*z1 + 1) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos (mul_pos hs0 hs0) hN1)
    have t1 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hN1)
    have t2 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hN1)
    have t3 := (mul_pos (mul_pos hzp0 hgs2) hU1)
    have t4 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hU1)
    have t5 := (mul_pos (mul_pos (mul_pos hs0 hs0) hgs2) hU1)
    have t6 := (mul_pos (mul_pos hs0 hzp1) hP2a)
    have t7 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hgs2) hP2a)
    have t8 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hP2a)
    have t9 := (mul_pos (mul_pos (mul_pos hs0 hs0) hgs2) hP2a)
    have t10 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp5)
    have t11 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hkp5)
    have t12 := (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hkp5)
    have t13 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hkp5)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13]
  · have t0 := (mul_pos hzp0 hN1)
    have t1 := (mul_pos hs0 hkp5)
    have t2 := (mul_pos hs1 hkp5)
    have t3 := mul_eq_zero_of_right ((k 4*x 0*x 1*z0) : ℝ) hg2
    have t4 := mul_eq_zero_of_right ((k 2*z0 - k 3*x 0*x 1*z0) : ℝ) hg2
    have t5 := mul_eq_zero_of_right ((k 5*x 1^2*z1) : ℝ) hg2
    have c0_2 := mul_eq_zero_of_right ((k 2*z0) : ℝ) hg2
    linarith [t0, t1, t2, t3, t4, t5, c0_2]
  · have hgs2 : 0 < 1 * ((-z0*z1 + 1) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos (mul_pos hzp0 hzp0) hN0)
    have t1 := (mul_pos (mul_pos hzp0 hs0) hN0)
    have t2 := (mul_pos (mul_pos hzp0 hs1) hN0)
    have t3 := (mul_pos (mul_pos hzp0 hgs2) hN0)
    have t4 := (mul_pos (mul_pos hs0 hgs2) hN0)
    have t5 := (mul_pos (mul_pos hzp0 hzp0) hP2b)
    have t6 := (mul_pos (mul_pos hzp0 hs0) hP2b)
    have t7 := (mul_pos (mul_pos hzp0 hs1) hP2b)
    have t8 := (mul_pos (mul_pos hzp0 hgs2) hP2b)
    have t9 := (mul_pos (mul_pos hs0 hgs2) hP2b)
    have t10 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    have t11 := (mul_pos (mul_pos hs0 hs0) hkp1)
    have t12 := (mul_pos hgs2 hkp4)
    have t13 := (mul_pos hs1 hkp5)
    have t14 := (mul_pos (mul_pos hs1 hs1) hkp5)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14]

set_option maxHeartbeats 20000000 in
theorem case_10_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have zN0 : ((-k 3*x 0*x 1*z1 + k 3*x 0*x 1 - k 4*x 0*x 1*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-k 3*x 0*x 1*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 2*z1 + k 2 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-k 3*x 0*x 1*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 2*z1 + k 2 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos hzp1 hN1)
  have t1 := (mul_pos hs1 hN1)
  have t2 := (mul_pos hs1 hkp3)
  have t3 := mul_eq_zero_of_right ((1) : ℝ) zN0
  linarith [t0, t1, t2, t3]

theorem atmostone_10 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0], ![0, 2], ![1, 1]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_10_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_10_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_10_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_10_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_10_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_10_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_10_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_10_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_12_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![0, 2], ![1, 0], ![2, 0]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0], ![2, 0], ![1, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![0, 2], ![1, 0], ![2, 0]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0], ![2, 0], ![1, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 2 * x 1 ^ 0 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 2 * y 1 ^ 0 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 0^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 4*x 0*z0 - k 4*x 0 - k 5*x 0^2*z0^2 + k 5*x 0^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 5*x 0^2*z0^2 + k 5*x 0^2*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 4*x 0*z0 - k 4*x 0 - k 5*x 0^2*z0^2 + k 5*x 0^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 5*x 0^2*z0^2 + k 5*x 0^2*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-2*k 2*z1 + 2*k 2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-2*k 2*z1 + 2*k 2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp1 hzp1) hN1)
  have t1 := (mul_pos (mul_pos hzp1 hs1) hN1)
  have t2 := (mul_pos (mul_pos hs1 hs1) hN1)
  have t3 := (mul_pos (mul_pos hzp1 hs1) hkp3)
  have t4 := (mul_pos (mul_pos hs1 hs1) hkp3)
  linarith [t0, t1, t2, t3, t4]

set_option maxHeartbeats 20000000 in
theorem case_12_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![0, 2], ![1, 0], ![2, 0]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0], ![2, 0], ![1, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![0, 2], ![1, 0], ![2, 0]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0], ![2, 0], ![1, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 2 * x 1 ^ 0 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 2 * y 1 ^ 0 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 0^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 4*x 0*z0 - k 4*x 0 - k 5*x 0^2*z0^2 + k 5*x 0^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 5*x 0^2*z0^2 + k 5*x 0^2*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 4*x 0*z0 - k 4*x 0 - k 5*x 0^2*z0^2 + k 5*x 0^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 5*x 0^2*z0^2 + k 5*x 0^2*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((0) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos hs0 hkp0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp5)
  linarith [t0, t1, t2, t3, t4, t5]

set_option maxHeartbeats 20000000 in
theorem case_12_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![0, 2], ![1, 0], ![2, 0]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0], ![2, 0], ![1, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![0, 2], ![1, 0], ![2, 0]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0], ![2, 0], ![1, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 2 * x 1 ^ 0 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 2 * y 1 ^ 0 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < 1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 0^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 4*x 0*z0 - k 4*x 0 - k 5*x 0^2*z0^2 + k 5*x 0^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 5*x 0^2*z0^2 + k 5*x 0^2*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 4*x 0*z0 - k 4*x 0 - k 5*x 0^2*z0^2 + k 5*x 0^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 5*x 0^2*z0^2 + k 5*x 0^2*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-2*k 2*z1 + 2*k 2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((-2*k 2*z1 + 2*k 2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos hs0 hkp0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp5)
  linarith [t0, t1, t2, t3, t4, t5]

set_option maxHeartbeats 20000000 in
theorem case_12_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![0, 2], ![1, 0], ![2, 0]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0], ![2, 0], ![1, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![0, 2], ![1, 0], ![2, 0]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0], ![2, 0], ![1, 0]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 2 * x 1 ^ 0 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 2 * y 1 ^ 0 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 0^2) : ℝ) := by have := hk 5; positivity
  have zN0 : ((0) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-2*k 2*z1 + 2*k 2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-2*k 2*z1 + 2*k 2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp1 hzp1) hU1)
  have t1 := (mul_pos (mul_pos hzp1 hs1) hU1)
  have t2 := (mul_pos (mul_pos hs1 hs1) hU1)
  have t3 := (mul_pos hs1 hkp2)
  have t4 := (mul_pos (mul_pos hzp1 hs1) hkp3)
  linarith [t0, t1, t2, t3, t4]

theorem atmostone_12 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![0, 2], ![1, 0], ![2, 0]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0], ![2, 0], ![1, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![0, 2], ![1, 0], ![2, 0]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0], ![2, 0], ![1, 0]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_12_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_12_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_12_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_12_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_12_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_12_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_12_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_12_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_15_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![0, 2], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0], ![1, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![0, 2], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0], ![1, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp2 : 0 < ((k 2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 0*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 4*x 0^2*z0^2 + k 4*x 0^2 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 4*x 0^2*z0^2 + k 4*x 0^2*z0 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 4*x 0^2*z0^2 + k 4*x 0^2 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 4*x 0^2*z0^2 + k 4*x 0^2*z0 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-2*k 2*z1 + 2*k 2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-2*k 2*z1 + 2*k 2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp1) hN0)
  have t1 := (mul_pos (mul_pos hs0 hzp1) hN0)
  have t2 := (mul_pos (mul_pos hzp1 hs1) hN0)
  have t3 := (mul_pos (mul_pos hs1 hs1) hN0)
  have t4 := (mul_pos (mul_pos hzp1 hzp1) hN1)
  have t5 := (mul_pos (mul_pos hzp1 hs1) hN1)
  have t6 := (mul_pos (mul_pos hs1 hs1) hN1)
  have t7 := (mul_pos hs0 hkp1)
  have t8 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t9 := (mul_pos hs1 hkp3)
  have t10 := (mul_pos (mul_pos hzp1 hs1) hkp3)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]

set_option maxHeartbeats 20000000 in
theorem case_15_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![0, 2], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0], ![1, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![0, 2], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0], ![1, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 0*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 4*x 0^2*z0^2 + k 4*x 0^2 + k 5*x 0*x 1*z0 - k 5*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 4*x 0^2*z0^2 + k 4*x 0^2*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 4*x 0^2*z0^2 + k 4*x 0^2 + k 5*x 0*x 1*z0 - k 5*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 4*x 0^2*z0^2 + k 4*x 0^2*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 0*x 1*z0 + k 5*x 0*x 1) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t1 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t4 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp0)
  have t6 := (mul_pos (mul_pos hs0 hs0) hkp0)
  have t7 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t8 := (mul_pos (mul_pos hs0 hs0) hkp1)
  have t9 := (mul_pos (mul_pos hzp0 hs0) hkp5)
  have t10 := mul_eq_zero_of_right ((1) : ℝ) zN1
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]

set_option maxHeartbeats 20000000 in
theorem case_15_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![0, 2], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0], ![1, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![0, 2], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0], ![1, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp2 : 0 < ((k 2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 0*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 4*x 0^2*z0^2 + k 4*x 0^2 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 4*x 0^2*z0^2 + k 4*x 0^2*z0 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 4*x 0^2*z0^2 + k 4*x 0^2 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 4*x 0^2*z0^2 + k 4*x 0^2*z0 + k 5*x 0*x 1*z0*z1 - k 5*x 0*x 1*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-2*k 2*z1 + 2*k 2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((-2*k 2*z1 + 2*k 2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1 - k 5*x 0*x 1*z0*z1 + k 5*x 0*x 1*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp0)
  have t4 := (mul_pos (mul_pos hs0 hs0) hkp0)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t6 := (mul_pos (mul_pos hzp0 hs0) hkp4)
  have t7 := (mul_pos (mul_pos hzp0 hs1) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7]

set_option maxHeartbeats 20000000 in
theorem case_15_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![0, 2], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0], ![1, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![0, 2], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0], ![1, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 0*x 1) : ℝ) := by have := hk 5; positivity
  have zN0 : ((k 5*x 0*x 1*z1 - k 5*x 0*x 1) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 - k 5*x 0*x 1*z1 + k 5*x 0*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-2*k 2*z1 + 2*k 2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 4*x 0^2*z1 + k 4*x 0^2) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 - k 5*x 0*x 1*z1 + k 5*x 0*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-2*k 2*z1 + 2*k 2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 4*x 0^2*z1 + k 4*x 0^2) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp1 hs1) hN1)
  have t1 := (mul_pos (mul_pos hs1 hs1) hN1)
  have t2 := (mul_pos (mul_pos hzp1 hzp1) hU1)
  have t3 := (mul_pos (mul_pos hzp1 hs1) hU1)
  have t4 := (mul_pos (mul_pos hzp1 hs1) hkp2)
  have t5 := (mul_pos hs1 hkp3)
  have t6 := (mul_pos (mul_pos hzp1 hs1) hkp4)
  have t7 := mul_eq_zero_of_right ((1) : ℝ) zN0
  have t8 := mul_eq_zero_of_right ((z1) : ℝ) zN0
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8]

theorem atmostone_15 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![0, 2], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0], ![1, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![0, 0], ![0, 2], ![2, 0], ![1, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0], ![1, 1], ![2, 0]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_15_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_15_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_15_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_15_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_15_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_15_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_15_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_15_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_17_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 1], ![1, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 1], ![1, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp4 : 0 < ((k 4*x 0) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - k 4*x 0*z0 + k 4*x 0 + k 5*x 1*z1 - k 5*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - k 5*x 1*z0 + k 5*x 1*z1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - k 4*x 0*z0 + k 4*x 0 + k 5*x 1*z1 - k 5*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - k 5*x 1*z0 + k 5*x 1*z1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 4*x 0*z0 - k 4*x 0 - k 5*x 1*z1 + k 5*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 4*x 0*z0 - k 4*x 0*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 4*x 0*z0 - k 4*x 0 - k 5*x 1*z1 + k 5*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((k 4*x 0*z0 - k 4*x 0*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((z0 - z1) : ℝ) 0 with hg4 | hg4 | hg4
  · have hgs4 : 0 < -1 * ((z0 - z1) : ℝ) := by linarith
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos hs1 hU0)
    have t1 := (mul_pos (mul_pos hzp0 hzp0) hU0)
    have t2 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t3 := (mul_pos (mul_pos hs0 hzp1) hU0)
    have t4 := (mul_pos (mul_pos hzp1 hzp1) hU0)
    have t5 := (mul_pos (mul_pos hs1 hgs4) hU0)
    have t6 := (mul_pos hs1 hP4b)
    have t7 := (mul_pos (mul_pos hzp0 hzp0) hP4b)
    have t8 := (mul_pos (mul_pos hzp0 hs0) hP4b)
    have t9 := (mul_pos (mul_pos hzp1 hzp1) hP4b)
    have t10 := (mul_pos (mul_pos hs1 hgs4) hP4b)
    have t11 := (mul_pos (mul_pos hgs4 hgs4) hP4b)
    have t12 := (mul_pos hs0 hkp0)
    have t13 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    have t14 := (mul_pos (mul_pos hzp0 hs1) hkp3)
    have t15 := (mul_pos (mul_pos hzp0 hgs4) hkp3)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15]
  · have t0 := hU1
    have c0_4 := mul_eq_zero_of_right ((k 4*x 0) : ℝ) hg4
    linarith [t0, c0_4]
  · have hgs4 : 0 < 1 * ((z0 - z1) : ℝ) := by linarith
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := hU1
    have t1 := hP4a
    linarith [t0, t1]

set_option maxHeartbeats 20000000 in
theorem case_17_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 1], ![1, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 1], ![1, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - k 4*x 0*z0 + k 4*x 0) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - k 5*x 1*z0 + k 5*x 1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - k 4*x 0*z0 + k 4*x 0) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - k 5*x 1*z0 + k 5*x 1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 4*x 0*z0 - k 4*x 0) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos hs0 hkp0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp3)
  have t6 := (mul_pos hs0 hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6]

set_option maxHeartbeats 20000000 in
theorem case_17_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 1], ![1, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 1], ![1, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp4 : 0 < ((k 4*x 0) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - k 4*x 0*z0 + k 4*x 0 + k 5*x 1*z1 - k 5*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - k 5*x 1*z0 + k 5*x 1*z1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 + k 2*x 0*z0 - k 2*x 0 - k 3*x 0^2*z0^2 + k 3*x 0^2 - k 4*x 0*z0 + k 4*x 0 + k 5*x 1*z1 - k 5*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 0^2*z0^2 + k 3*x 0^2*z0 - k 5*x 1*z0 + k 5*x 1*z1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 4*x 0*z0 - k 4*x 0 - k 5*x 1*z1 + k 5*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 4*x 0*z0 - k 4*x 0*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 4*x 0*z0 - k 4*x 0 - k 5*x 1*z1 + k 5*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((k 4*x 0*z0 - k 4*x 0*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := hN1
  have t1 := (mul_pos hs0 hkp4)
  have t2 := (mul_pos hs1 hkp5)
  linarith [t0, t1, t2]

set_option maxHeartbeats 20000000 in
theorem case_17_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 1], ![1, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 1], ![1, 0]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have zN0 : ((k 5*x 1*z1 - k 5*x 1) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-k 5*x 1*z1 + k 5*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 4*x 0*z1 + k 4*x 0) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-k 5*x 1*z1 + k 5*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 4*x 0*z1 + k 4*x 0) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := hN1
  have t1 := mul_eq_zero_of_right ((1) : ℝ) zN0
  linarith [t0, t1]

theorem atmostone_17 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 1], ![1, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![2, 0], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![2, 0], ![1, 0], ![0, 1], ![1, 0]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_17_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_17_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_17_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_17_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_17_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_17_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_17_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_17_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_18_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![1, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![1, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp4 : 0 < ((k 4*x 0) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 4*x 0*z0 + k 4*x 0 + k 5*x 1*z1 - k 5*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 5*x 1*z0 + k 5*x 1*z1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 4*x 0*z0 + k 4*x 0 + k 5*x 1*z1 - k 5*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 5*x 1*z0 + k 5*x 1*z1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0*z0 - k 4*x 0 - k 5*x 1*z1 + k 5*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0*z0 - k 4*x 0*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0*z0 - k 4*x 0 - k 5*x 1*z1 + k 5*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0*z0 - k 4*x 0*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((z0 - z1) : ℝ) 0 with hg4 | hg4 | hg4
  · have hgs4 : 0 < -1 * ((z0 - z1) : ℝ) := by linarith
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos hs1 hU0)
    have t1 := (mul_pos (mul_pos hzp0 hzp0) hU0)
    have t2 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t3 := (mul_pos (mul_pos hzp1 hzp1) hU0)
    have t4 := (mul_pos (mul_pos hs1 hgs4) hU0)
    have t5 := (mul_pos (mul_pos hgs4 hgs4) hU0)
    have t6 := (mul_pos (mul_pos hzp0 hzp0) hP4b)
    have t7 := (mul_pos (mul_pos hzp0 hs0) hP4b)
    have t8 := (mul_pos (mul_pos hs0 hs0) hP4b)
    have t9 := (mul_pos (mul_pos hzp0 hgs4) hkp0)
    have t10 := (mul_pos (mul_pos hs0 hs0) hkp0)
    have t11 := (mul_pos (mul_pos hs0 hzp1) hkp0)
    have t12 := (mul_pos (mul_pos hzp1 hs1) hkp0)
    have t13 := (mul_pos (mul_pos hs1 hs1) hkp0)
    have t14 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14]
  · have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
    have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
    have t3 := (mul_pos hs0 hkp0)
    have t4 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    have t5 := mul_eq_zero_of_right ((k 4*x 0 - k 5*x 1) : ℝ) hg4
    have c0_4 := mul_eq_zero_of_right ((k 4*x 0*z0^2) : ℝ) hg4
    have c1_4 := mul_eq_zero_of_right ((-k 4*x 0*z0^2 + k 4*x 0*z0) : ℝ) hg4
    have c2_4 := mul_eq_zero_of_right ((k 4*x 0*z0^2 - 2*k 4*x 0*z0 + k 4*x 0) : ℝ) hg4
    linarith [t0, t1, t2, t3, t4, t5, c0_4, c1_4, c2_4]
  · have hgs4 : 0 < 1 * ((z0 - z1) : ℝ) := by linarith
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp1 hgs4) hN1)
    have t1 := (mul_pos (mul_pos hs1 hgs4) hN1)
    have t2 := (mul_pos (mul_pos hs0 hzp1) hU1)
    have t3 := (mul_pos (mul_pos hs0 hs1) hU1)
    have t4 := (mul_pos (mul_pos hzp1 hzp1) hU1)
    have t5 := (mul_pos (mul_pos hzp1 hs1) hU1)
    have t6 := (mul_pos hzp1 hP4a)
    have t7 := (mul_pos (mul_pos hs0 hs0) hP4b)
    have t8 := (mul_pos (mul_pos hs0 hgs4) hP4b)
    have t9 := (mul_pos (mul_pos hzp1 hs1) hP4b)
    have t10 := (mul_pos (mul_pos hgs4 hgs4) hP4b)
    have t11 := (mul_pos (mul_pos hzp1 hgs4) hkp2)
    have t12 := (mul_pos (mul_pos hzp0 hs0) hkp3)
    have t13 := (mul_pos (mul_pos hgs4 hgs4) hkp3)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13]

set_option maxHeartbeats 20000000 in
theorem case_18_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![1, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![1, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 4*x 0*z0 + k 4*x 0) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 5*x 1*z0 + k 5*x 1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 4*x 0*z0 + k 4*x 0) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 5*x 1*z0 + k 5*x 1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0 + k 3*x 0*x 1 + k 4*x 0*z0 - k 4*x 0) : ℝ) = 0 := by linear_combination Ey1 - Ex1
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
theorem case_18_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![1, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![1, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp4 : 0 < ((k 4*x 0) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 4*x 0*z0 + k 4*x 0 + k 5*x 1*z1 - k 5*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 5*x 1*z0 + k 5*x 1*z1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 4*x 0*z0 + k 4*x 0 + k 5*x 1*z1 - k 5*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 5*x 1*z0 + k 5*x 1*z1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0*z0 - k 4*x 0 - k 5*x 1*z1 + k 5*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0*z0 - k 4*x 0*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0*z0 - k 4*x 0 - k 5*x 1*z1 + k 5*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0*z0 - k 4*x 0*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hN0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t3 := (mul_pos hs0 hkp1)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t5 := (mul_pos hs0 hkp4)
  have t6 := (mul_pos hs1 hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6]

set_option maxHeartbeats 20000000 in
theorem case_18_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![1, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![1, 0]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have zN0 : ((k 5*x 1*z1 - k 5*x 1) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-k 3*x 0*x 1*z1 + k 3*x 0*x 1 - k 5*x 1*z1 + k 5*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 2*x 0*z1 + k 2*x 0 - k 4*x 0*z1 + k 4*x 0) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-k 3*x 0*x 1*z1 + k 3*x 0*x 1 - k 5*x 1*z1 + k 5*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 2*x 0*z1 + k 2*x 0 - k 4*x 0*z1 + k 4*x 0) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := hU1
  have t1 := (mul_pos hs1 hkp2)
  have t2 := (mul_pos hs1 hkp4)
  linarith [t0, t1, t2]

theorem atmostone_18 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![1, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0], ![0, 1], ![1, 0]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_18_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_18_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_18_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_18_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_18_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_18_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_18_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_18_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_19_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 1], ![1, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0], ![0, 2], ![1, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 1], ![1, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0], ![0, 2], ![1, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 1 + (2) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (-2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 1 + (2) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (-2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp3 : 0 < ((k 3*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 + k 3*x 1*z1 - k 3*x 1 - k 4*x 0*z0 + k 4*x 0 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1*z0 + k 3*x 1*z1 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 + k 3*x 1*z1 - k 3*x 1 - k 4*x 0*z0 + k 4*x 0 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1*z0 + k 3*x 1*z1 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 1*z1 + k 3*x 1 + 2*k 4*x 0*z0 - 2*k 4*x 0 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0*z0 - k 2*x 0*z1 + 2*k 4*x 0*z0 - 2*k 4*x 0*z1 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 2*x 0*z0 - k 2*x 0 - k 3*x 1*z1 + k 3*x 1 + 2*k 4*x 0*z0 - 2*k 4*x 0 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((k 2*x 0*z0 - k 2*x 0*z1 + 2*k 4*x 0*z0 - 2*k 4*x 0*z1 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((z0 - z1) : ℝ) 0 with hg2 | hg2 | hg2
  · have hgs2 : 0 < -1 * ((z0 - z1) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hgs2) hN0)
    have t1 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs2) hN0)
    have t2 := (mul_pos (mul_pos (mul_pos hzp0 hgs2) hgs2) hN0)
    have t3 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hgs2) hN0)
    have t4 := (mul_pos (mul_pos (mul_pos hs0 hs1) hgs2) hN0)
    have t5 := (mul_pos hs1 hU0)
    have t6 := (mul_pos (mul_pos hs0 hs0) hU1)
    have t7 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hU1)
    have t8 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hU1)
    have t9 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs2) hU1)
    have t10 := (mul_pos (mul_pos (mul_pos hzp0 hgs2) hgs2) hU1)
    have t11 := (mul_pos hs1 hP2a)
    have t12 := (mul_pos hgs2 hP2a)
    have t13 := (mul_pos (mul_pos hs0 hs1) hkp0)
    have t14 := (mul_pos (mul_pos hs0 hgs2) hkp1)
    have t15 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp1)
    have t16 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hkp1)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16]
  · have t0 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t1 := (mul_pos (mul_pos hzp0 hzp1) hU0)
    have t2 := (mul_pos (mul_pos hzp0 hs1) hU0)
    have t3 := (mul_pos (mul_pos hs0 hs0) hU0)
    have t4 := (mul_pos hs0 hU1)
    have t5 := (mul_pos (mul_pos hzp0 hzp1) hU1)
    have t6 := (mul_pos (mul_pos hzp0 hs1) hU1)
    have t7 := (mul_pos hs0 hkp0)
    have t8 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    have t9 := mul_eq_zero_of_right ((k 4*x 0) : ℝ) hg2
    have t10 := mul_eq_zero_of_right ((k 5*x 1^2) : ℝ) hg2
    have t11 := mul_eq_zero_of_right ((k 2*x 0 - k 3*x 1) : ℝ) hg2
    have c0_2 := mul_eq_zero_of_right ((-k 2*x 0*z0^2 + k 2*x 0*z0) : ℝ) hg2
    have c1_2 := mul_eq_zero_of_right ((k 2*x 0*z0*z1) : ℝ) hg2
    have c2_2 := mul_eq_zero_of_right ((-k 2*x 0*z0*z1 + k 2*x 0*z0) : ℝ) hg2
    have c3_2 := mul_eq_zero_of_right ((k 2*x 0*z0^2 - 2*k 2*x 0*z0 + k 2*x 0) : ℝ) hg2
    have c4_2 := mul_eq_zero_of_right ((-k 2*x 0*z0 + k 2*x 0) : ℝ) hg2
    have c5_2 := mul_eq_zero_of_right ((k 2*x 0*z0*z1) : ℝ) hg2
    have c6_2 := mul_eq_zero_of_right ((-k 2*x 0*z0*z1 + k 2*x 0*z0) : ℝ) hg2
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, c0_2, c1_2, c2_2, c3_2, c4_2, c5_2, c6_2]
  · have hgs2 : 0 < 1 * ((z0 - z1) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos hs1 hU1)
    have t1 := (mul_pos (mul_pos hzp1 hzp1) hU1)
    have t2 := (mul_pos (mul_pos hzp1 hs1) hU1)
    have t3 := (mul_pos (mul_pos hs0 hs0) hP2a)
    have t4 := (mul_pos (mul_pos hs0 hgs2) hP2a)
    have t5 := (mul_pos (mul_pos hzp1 hzp1) hP2a)
    have t6 := (mul_pos (mul_pos hzp1 hs1) hP2a)
    have t7 := (mul_pos (mul_pos hgs2 hgs2) hP2a)
    have t8 := (mul_pos hgs2 hkp4)
    have t9 := (mul_pos (mul_pos hzp1 hs1) hkp5)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]

set_option maxHeartbeats 20000000 in
theorem case_19_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 1], ![1, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0], ![0, 2], ![1, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 1], ![1, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0], ![0, 2], ![1, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 1 + (2) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (-2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 1 + (2) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (-2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 - k 4*x 0*z0 + k 4*x 0) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1*z0 + k 3*x 1 - k 5*x 1^2*z0 + k 5*x 1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 - k 4*x 0*z0 + k 4*x 0) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1*z0 + k 3*x 1 - k 5*x 1^2*z0 + k 5*x 1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 2*x 0*z0 - k 2*x 0 + 2*k 4*x 0*z0 - 2*k 4*x 0) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t1 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp0)
  have t5 := (mul_pos hs0 hkp1)
  have t6 := (mul_pos (mul_pos hs0 hs0) hkp2)
  have t7 := (mul_pos (mul_pos hzp0 hs0) hkp3)
  have t8 := (mul_pos (mul_pos hzp0 hs0) hkp5)
  have t9 := mul_eq_zero_of_right ((1) : ℝ) zN1
  have t10 := mul_eq_zero_of_right ((z0) : ℝ) zN1
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]

set_option maxHeartbeats 20000000 in
theorem case_19_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 1], ![1, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0], ![0, 2], ![1, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 1], ![1, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0], ![0, 2], ![1, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 1 + (2) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (-2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 1 + (2) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (-2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp3 : 0 < ((k 3*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 + k 3*x 1*z1 - k 3*x 1 - k 4*x 0*z0 + k 4*x 0 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1*z0 + k 3*x 1*z1 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 + k 3*x 1*z1 - k 3*x 1 - k 4*x 0*z0 + k 4*x 0 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1*z0 + k 3*x 1*z1 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 1*z1 + k 3*x 1 + 2*k 4*x 0*z0 - 2*k 4*x 0 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0*z0 - k 2*x 0*z1 + 2*k 4*x 0*z0 - 2*k 4*x 0*z1 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 2*x 0*z0 - k 2*x 0 - k 3*x 1*z1 + k 3*x 1 + 2*k 4*x 0*z0 - 2*k 4*x 0 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((k 2*x 0*z0 - k 2*x 0*z1 + 2*k 4*x 0*z0 - 2*k 4*x 0*z1 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t1 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp0)
  have t5 := (mul_pos hs0 hkp1)
  have t6 := (mul_pos (mul_pos hs0 hs0) hkp2)
  have t7 := (mul_pos hs1 hkp3)
  have t8 := (mul_pos (mul_pos hzp0 hs0) hkp3)
  have t9 := (mul_pos (mul_pos hs0 hs0) hkp4)
  have t10 := (mul_pos (mul_pos hzp0 hs0) hkp5)
  have t11 := (mul_pos (mul_pos hzp0 hs1) hkp5)
  have t12 := (mul_pos (mul_pos hs0 hs1) hkp5)
  have t13 := (mul_pos (mul_pos hs1 hs1) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13]

set_option maxHeartbeats 20000000 in
theorem case_19_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 1], ![1, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0], ![0, 2], ![1, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 1], ![1, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0], ![0, 2], ![1, 0]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 1 + (2) * k 4 * x 0 ^ 1 * x 1 ^ 0 + (-2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 1 + (2) * k 4 * y 0 ^ 1 * y 1 ^ 0 + (-2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have zN0 : ((k 3*x 1*z1 - k 3*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-k 3*x 1*z1 + k 3*x 1 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 2*x 0*z1 + k 2*x 0 - 2*k 4*x 0*z1 + 2*k 4*x 0 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-k 3*x 1*z1 + k 3*x 1 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 2*x 0*z1 + k 2*x 0 - 2*k 4*x 0*z1 + 2*k 4*x 0 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp1 hzp1) hN1)
  have t1 := (mul_pos (mul_pos hzp1 hs1) hN1)
  have t2 := (mul_pos (mul_pos hs1 hs1) hN1)
  have t3 := (mul_pos (mul_pos hzp1 hs1) hkp5)
  have t4 := (mul_pos (mul_pos hs1 hs1) hkp5)
  have t5 := mul_eq_zero_of_right ((1) : ℝ) zN0
  linarith [t0, t1, t2, t3, t4, t5]

theorem atmostone_19 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 1], ![1, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0], ![0, 2], ![1, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 1], ![1, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0], ![0, 2], ![1, 0]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_19_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_19_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_19_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_19_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_19_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_19_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_19_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_19_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_20_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0], ![0, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0], ![0, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 1 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 1 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp3 : 0 < ((k 3*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 + k 3*x 1*z1 - k 3*x 1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1*z1 - 2*k 5*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1*z0 + k 3*x 1*z1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1*z1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 + k 3*x 1*z1 - k 3*x 1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1*z1 - 2*k 5*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1*z0 + k 3*x 1*z1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1*z1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 1*z1 + k 3*x 1 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 1*z1 + k 5*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0*z0 - k 2*x 0*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 2*x 0*z0 - k 2*x 0 - k 3*x 1*z1 + k 3*x 1 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 1*z1 + k 5*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((k 2*x 0*z0 - k 2*x 0*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((z0 - z1) : ℝ) 0 with hg2 | hg2 | hg2
  · have hgs2 : 0 < -1 * ((z0 - z1) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos (mul_pos hzp0 hgs2) hN0)
    have t1 := (mul_pos (mul_pos hs0 hgs2) hN0)
    have t2 := (mul_pos hs1 hU0)
    have t3 := (mul_pos (mul_pos hzp0 hzp0) hU0)
    have t4 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t5 := (mul_pos (mul_pos hzp0 hs1) hP2a)
    have t6 := (mul_pos (mul_pos hzp0 hgs2) hP2a)
    have t7 := (mul_pos (mul_pos hs0 hs1) hP2a)
    have t8 := (mul_pos (mul_pos hs0 hgs2) hP2a)
    have t9 := (mul_pos (mul_pos hzp0 hzp1) hP2b)
    have t10 := (mul_pos (mul_pos hzp0 hs1) hP2b)
    have t11 := (mul_pos (mul_pos hzp0 hs0) hkp0)
    have t12 := (mul_pos (mul_pos hs1 hs1) hkp0)
    have t13 := (mul_pos (mul_pos hs1 hgs2) hkp0)
    have t14 := (mul_pos hgs2 hkp1)
    have t15 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    have t16 := (mul_pos (mul_pos hzp1 hs1) hkp1)
    have t17 := (mul_pos (mul_pos hgs2 hgs2) hkp1)
    have t18 := (mul_pos (mul_pos hs0 hzp1) hkp4)
    have t19 := (mul_pos (mul_pos hzp0 hgs2) hkp5)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19]
  · have t0 := (mul_pos hs0 hU0)
    have t1 := (mul_pos (mul_pos hzp0 hzp0) hU0)
    have t2 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t3 := (mul_pos (mul_pos hzp0 hzp0) hU1)
    have t4 := (mul_pos (mul_pos hzp0 hs0) hU1)
    have t5 := (mul_pos (mul_pos hzp1 hs1) hU1)
    have t6 := (mul_pos (mul_pos hs1 hs1) hU1)
    have t7 := (mul_pos (mul_pos hzp0 hs0) hkp0)
    have t8 := (mul_pos (mul_pos hs0 hs0) hkp0)
    have t9 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    have t10 := mul_eq_zero_of_right ((k 4*x 0^2) : ℝ) hg2
    have t11 := mul_eq_zero_of_right ((k 5*x 1) : ℝ) hg2
    have t12 := mul_eq_zero_of_right ((k 2*x 0 - k 3*x 1) : ℝ) hg2
    have t13 := mul_eq_zero_of_right ((k 4*x 0^2*z1) : ℝ) hg2
    have t14 := mul_eq_zero_of_right ((k 4*x 0^2*z0^2) : ℝ) hg2
    have c0_2 := mul_eq_zero_of_right ((-k 2*x 0*z0 + k 2*x 0) : ℝ) hg2
    have c1_2 := mul_eq_zero_of_right ((k 2*x 0*z0^2) : ℝ) hg2
    have c2_2 := mul_eq_zero_of_right ((-k 2*x 0*z0^2 + k 2*x 0*z0) : ℝ) hg2
    have c3_2 := mul_eq_zero_of_right ((k 2*x 0*z0^2) : ℝ) hg2
    have c4_2 := mul_eq_zero_of_right ((-k 2*x 0*z0^2 + k 2*x 0*z0) : ℝ) hg2
    have c5_2 := mul_eq_zero_of_right ((-k 2*x 0*z1^2 + k 2*x 0*z1) : ℝ) hg2
    have c6_2 := mul_eq_zero_of_right ((k 2*x 0*z1^2 - 2*k 2*x 0*z1 + k 2*x 0) : ℝ) hg2
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, c0_2, c1_2, c2_2, c3_2, c4_2, c5_2, c6_2]
  · have hgs2 : 0 < 1 * ((z0 - z1) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hU0)
    have t1 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hgs2) hU0)
    have t2 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hU0)
    have t3 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hU0)
    have t4 := (mul_pos (mul_pos (mul_pos hs0 hs0) hgs2) hU0)
    have t5 := (mul_pos (mul_pos (mul_pos hs0 hs1) hgs2) hU0)
    have t6 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hgs2) hU0)
    have t7 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hU0)
    have t8 := (mul_pos (mul_pos (mul_pos hs1 hgs2) hgs2) hU0)
    have t9 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hN1)
    have t10 := (mul_pos (mul_pos (mul_pos hzp0 hgs2) hgs2) hN1)
    have t11 := (mul_pos (mul_pos (mul_pos hs0 hs0) hgs2) hN1)
    have t12 := (mul_pos (mul_pos (mul_pos hs0 hgs2) hgs2) hN1)
    have t13 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hgs2) hN1)
    have t14 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs2) hN1)
    have t15 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hU1)
    have t16 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hU1)
    have t17 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hU1)
    have t18 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hP2b)
    have t19 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hgs2) hP2b)
    have t20 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hP2b)
    have t21 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hP2b)
    have t22 := (mul_pos (mul_pos (mul_pos hs0 hs0) hgs2) hP2b)
    have t23 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp0)
    have t24 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hkp0)
    have t25 := (mul_pos (mul_pos (mul_pos hs0 hs0) hgs2) hkp0)
    have t26 := (mul_pos (mul_pos hs0 hgs2) hkp1)
    have t27 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hkp1)
    have t28 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hkp1)
    have t29 := (mul_pos (mul_pos (mul_pos hs0 hgs2) hgs2) hkp1)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29]

set_option maxHeartbeats 20000000 in
theorem case_20_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0], ![0, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0], ![0, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 1 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 1 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1*z0 + k 3*x 1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1*z0 + k 3*x 1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 2*x 0*z0 - k 2*x 0 + k 4*x 0^2*z0^2 - k 4*x 0^2) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hN0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hN0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hN0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t4 := (mul_pos (mul_pos hs0 hs0) hkp1)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp4)
  have t6 := (mul_pos (mul_pos hs0 hs0) hkp4)
  have t7 := mul_eq_zero_of_right ((1) : ℝ) zN1
  linarith [t0, t1, t2, t3, t4, t5, t6, t7]

set_option maxHeartbeats 20000000 in
theorem case_20_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0], ![0, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0], ![0, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 1 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 1 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp3 : 0 < ((k 3*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 + k 3*x 1*z1 - k 3*x 1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1*z1 - 2*k 5*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1*z0 + k 3*x 1*z1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1*z1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2 - k 2*x 0*z0 + k 2*x 0 + k 3*x 1*z1 - k 3*x 1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1*z1 - 2*k 5*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-2*k 0*z0 + 2*k 0 - 2*k 1*x 0^2*z0^2 + 2*k 1*x 0^2*z0 - k 3*x 1*z0 + k 3*x 1*z1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1*z1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 1*z1 + k 3*x 1 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 1*z1 + k 5*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0*z0 - k 2*x 0*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 2*x 0*z0 - k 2*x 0 - k 3*x 1*z1 + k 3*x 1 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 1*z1 + k 5*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((k 2*x 0*z0 - k 2*x 0*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hN1)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hN1)
  have t2 := (mul_pos (mul_pos hs0 hs0) hN1)
  have t3 := (mul_pos hs0 hkp2)
  have t4 := (mul_pos (mul_pos hzp0 hs1) hkp3)
  have t5 := (mul_pos (mul_pos hs0 hs1) hkp3)
  have t6 := (mul_pos (mul_pos hzp0 hs0) hkp4)
  have t7 := (mul_pos (mul_pos hs0 hs0) hkp4)
  have t8 := (mul_pos hs1 hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8]

set_option maxHeartbeats 20000000 in
theorem case_20_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0], ![0, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0], ![0, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (2) * k 0 * x 0 ^ 0 * x 1 ^ 0 + (-2) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 1 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (2) * k 0 * y 0 ^ 0 * y 1 ^ 0 + (-2) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 1 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have zN0 : ((k 3*x 1*z1 - k 3*x 1 + 2*k 5*x 1*z1 - 2*k 5*x 1) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-k 3*x 1*z1 + k 3*x 1 - k 5*x 1*z1 + k 5*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 2*x 0*z1 + k 2*x 0 - k 4*x 0^2*z1 + k 4*x 0^2) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-k 3*x 1*z1 + k 3*x 1 - k 5*x 1*z1 + k 5*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 2*x 0*z1 + k 2*x 0 - k 4*x 0^2*z1 + k 4*x 0^2) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := hU1
  have t1 := (mul_pos hs1 hkp2)
  have t2 := (mul_pos hs1 hkp4)
  linarith [t0, t1, t2]

theorem atmostone_20 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0], ![0, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![0, 0], ![2, 0], ![1, 0], ![0, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0], ![0, 1], ![2, 0]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_20_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_20_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_20_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_20_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_20_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_20_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_20_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_20_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

end CSTR.Cert2_1
