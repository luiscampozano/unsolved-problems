import CSTR.Injective

/-!
# At most one positive steady state: two-species three-reaction networks

Certificates of infeasibility found by linear programming and checked here by the kernel
(scripts/lean_certs2.py). No SMT solver is trusted.
-/

namespace CSTR.Cert2_7

open CSTR.Inj
set_option maxHeartbeats 20000000 in
theorem case_106_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![0, 1], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![0, 1], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![0, 1], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![0, 1], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 1 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 1 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 0 * x 1 ^ 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 0 * y 1 ^ 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-k 0*x 0*z0 + k 0*x 0 + k 1*x 1*z1 - k 1*x 1 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 1*z0 + k 1*x 1*z1 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-k 0*x 0*z0 + k 0*x 0 + k 1*x 1*z1 - k 1*x 1 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 1*z0 + k 1*x 1*z1 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 1*z1 + k 1*x 1 + k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 0*x 0*z0 - k 0*x 0*z1 + k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 1*z1 + k 1*x 1 + k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0*z1 + k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := hN0
  have t1 := hN1
  linarith [t0, t1]

set_option maxHeartbeats 20000000 in
theorem case_106_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![0, 1], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![0, 1], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![0, 1], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![0, 1], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 1 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 1 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 0 * x 1 ^ 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 0 * y 1 ^ 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-k 0*x 0*z0 + k 0*x 0 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0 - k 3*x 0*x 1 - k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 1*z0 + k 1*x 1 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 - k 5*x 1^2*z0 + k 5*x 1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-k 0*x 0*z0 + k 0*x 0 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0 - k 3*x 0*x 1 - k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 1*z0 + k 1*x 1 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 - k 5*x 1^2*z0 + k 5*x 1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 0*x 0*z0 - k 0*x 0 + k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0 + k 3*x 0*x 1 + k 4*x 0*x 1*z0 - k 4*x 0*x 1) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := hN0
  have t1 := mul_eq_zero_of_right ((1) : ℝ) zN1
  linarith [t0, t1]

set_option maxHeartbeats 20000000 in
theorem case_106_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![0, 1], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![0, 1], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![0, 1], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![0, 1], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 1 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 1 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 0 * x 1 ^ 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 0 * y 1 ^ 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < 1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-k 0*x 0*z0 + k 0*x 0 + k 1*x 1*z1 - k 1*x 1 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 1*z0 + k 1*x 1*z1 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-k 0*x 0*z0 + k 0*x 0 + k 1*x 1*z1 - k 1*x 1 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 1*z0 + k 1*x 1*z1 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 1*z1 + k 1*x 1 + k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 0*x 0*z0 - k 0*x 0*z1 + k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 1*z1 + k 1*x 1 + k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((k 0*x 0*z0 - k 0*x 0*z1 + k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t1 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hU0)
  have t2 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs1) hU1)
  have t4 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp0)
  have t5 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hkp0)
  have t6 := (mul_pos (mul_pos hs0 hs0) hkp1)
  have t7 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hkp1)
  have t8 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hkp1)
  have t9 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hkp2)
  have t10 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp2)
  have t11 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hkp2)
  have t12 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hkp5)
  have t13 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hkp5)
  have t14 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hkp5)
  have t15 := (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hkp5)
  have t16 := (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16]

set_option maxHeartbeats 20000000 in
theorem case_106_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![0, 1], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![0, 1], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![0, 1], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![0, 1], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (1) * k 1 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (1) * k 1 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 0 * x 1 ^ 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 0 * y 1 ^ 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have zN0 : ((k 1*x 1*z1 - k 1*x 1 + k 3*x 0*x 1*z1 - k 3*x 0*x 1 - k 4*x 0*x 1*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-k 1*x 1*z1 + k 1*x 1 - k 3*x 0*x 1*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 0*x 0*z1 + k 0*x 0 - k 2*x 0^2*z1 + k 2*x 0^2 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-k 1*x 1*z1 + k 1*x 1 - k 3*x 0*x 1*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 0*x 0*z1 + k 0*x 0 - k 2*x 0^2*z1 + k 2*x 0^2 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := hN1
  have t1 := mul_eq_zero_of_right ((1) : ℝ) zN0
  linarith [t0, t1]

theorem atmostone_106 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![0, 1], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![0, 1], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![0, 1], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![0, 1], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_106_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_106_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_106_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_106_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_106_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_106_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_106_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_106_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_108_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1*z1 - 2*k 5*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1*z1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1*z1 - 2*k 5*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1*z1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 1*z1 + k 5*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 1*z1 + k 5*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((-z0 + z1) : ℝ) 0 with hh0 | hh0 | hh0
  · have hhs0 : 0 < -1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos (mul_pos hs0 hs1) hU0)
    have t1 := (mul_pos (mul_pos hzp1 hhs0) hU0)
    have t2 := (mul_pos (mul_pos hs1 hhs0) hU0)
    have t3 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hU0)
    have t4 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hU0)
    have t5 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hU0)
    have t6 := (mul_pos (mul_pos (mul_pos hzp1 hhs0) hhs0) hU0)
    have t7 := (mul_pos (mul_pos hzp1 hhs0) hN1)
    have t8 := (mul_pos (mul_pos hhs0 hhs0) hN1)
    have t9 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hhs0) hN1)
    have t10 := (mul_pos (mul_pos (mul_pos hs0 hs0) hhs0) hN1)
    have t11 := (mul_pos hs0 hU1)
    have t12 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hkp1)
    have t13 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hhs0) hkp1)
    have t14 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hkp3)
    have t15 := (mul_pos (mul_pos (mul_pos hs1 hs1) hhs0) hkp3)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15]
  · have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
    have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
    have t3 := (mul_pos (mul_pos hzp0 hzp0) hU1)
    have t4 := (mul_pos (mul_pos hzp0 hs0) hU1)
    have t5 := (mul_pos (mul_pos hs0 hs0) hU1)
    have t6 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    have t7 := (mul_pos (mul_pos hzp0 hs0) hkp3)
    have t8 := mul_eq_zero_of_right ((k 2*x 0) : ℝ) hh0
    have t9 := mul_eq_zero_of_right ((k 3*x 0*x 1) : ℝ) hh0
    have t10 := mul_eq_zero_of_right ((k 4*x 0^2) : ℝ) hh0
    have t11 := mul_eq_zero_of_right ((k 5*x 1) : ℝ) hh0
    have t12 := mul_eq_zero_of_right ((k 3*x 0*x 1*z0) : ℝ) hh0
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12]
  · have hhs0 : 0 < 1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos (mul_pos hzp0 hzp1) hU0)
    have t1 := (mul_pos (mul_pos hzp0 hs1) hU0)
    have t2 := (mul_pos (mul_pos hzp1 hhs0) hU0)
    have t3 := (mul_pos (mul_pos hs1 hs1) hU0)
    have t4 := (mul_pos (mul_pos hs1 hhs0) hU0)
    have t5 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    have t6 := (mul_pos (mul_pos hzp0 hs0) hkp4)
    have t7 := (mul_pos hhs0 hkp5)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7]

set_option maxHeartbeats 20000000 in
theorem case_108_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0 + k 3*x 0*x 1 + k 4*x 0^2*z0^2 - k 4*x 0^2) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp4)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp5)
  have t6 := (mul_pos (mul_pos hs0 hs0) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6]

set_option maxHeartbeats 20000000 in
theorem case_108_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1*z1 - 2*k 5*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1*z1) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1*z1 - 2*k 5*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1*z0 + 2*k 5*x 1*z1) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 1*z1 + k 5*x 1) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0^2*z0^2 - k 4*x 0^2 - k 5*x 1*z1 + k 5*x 1) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0^2*z0^2 - k 4*x 0^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp4)
  have t5 := (mul_pos hs1 hkp5)
  have t6 := (mul_pos (mul_pos hzp0 hs0) hkp5)
  have t7 := (mul_pos (mul_pos hs0 hs0) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7]

set_option maxHeartbeats 20000000 in
theorem case_108_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 1], ![2, 0]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 1 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 1 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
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

theorem atmostone_108 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 1], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 1]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 1], ![2, 0]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_108_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_108_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_108_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_108_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_108_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_108_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_108_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_108_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_110_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp1 hzp1) hU0)
  have t1 := (mul_pos (mul_pos hzp1 hs1) hU0)
  have t2 := (mul_pos (mul_pos hs1 hs1) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  linarith [t0, t1, t2, t3]

set_option maxHeartbeats 20000000 in
theorem case_110_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey1
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0 + k 3*x 0*x 1) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  linarith [t0, t1, t2, t3]

set_option maxHeartbeats 20000000 in
theorem case_110_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 2*x 0*z0 - k 2*x 0 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((k 2*x 0*z0 - k 2*x 0*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  linarith [t0, t1, t2, t3]

set_option maxHeartbeats 20000000 in
theorem case_110_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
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

theorem atmostone_110 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![1, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![1, 0], ![0, 2], ![0, 1]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_110_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_110_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_110_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_110_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_110_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_110_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_110_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_110_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_127_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((-z0^2 + z0) : ℝ) 0 with hg0 | hg0 | hg0 <;> rcases lt_trichotomy ((z0^2 - z0*z1) : ℝ) 0 with hg2 | hg2 | hg2 <;> rcases lt_trichotomy ((-z1^2 + z1) : ℝ) 0 with hg4 | hg4 | hg4
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < -1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hgs4 : 0 < -1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp0 hs1) hN0)
    have t1 := (mul_pos (mul_pos hs0 hgs0) hN0)
    have t2 := (mul_pos (mul_pos hs0 hgs4) hN0)
    have t3 := (mul_pos (mul_pos hzp1 hs1) hN0)
    have t4 := (mul_pos (mul_pos hzp1 hgs2) hN0)
    have t5 := (mul_pos (mul_pos hzp0 hgs4) hU0)
    have t6 := (mul_pos (mul_pos hs0 hgs0) hU0)
    have t7 := (mul_pos (mul_pos hzp1 hgs2) hU0)
    have t8 := (mul_pos (mul_pos hzp1 hgs4) hU0)
    have t9 := (mul_pos (mul_pos hzp0 hs1) hN1)
    have t10 := (mul_pos (mul_pos hzp0 hgs2) hN1)
    have t11 := (mul_pos (mul_pos hs0 hgs2) hN1)
    have t12 := (mul_pos (mul_pos hzp1 hgs4) hN1)
    have t13 := (mul_pos (mul_pos hs1 hgs0) hN1)
    have t14 := (mul_pos (mul_pos hs1 hgs2) hN1)
    have t15 := (mul_pos (mul_pos hzp0 hgs0) hU1)
    have t16 := (mul_pos (mul_pos hs0 hgs0) hU1)
    have t17 := (mul_pos (mul_pos hzp1 hs1) hU1)
    have t18 := (mul_pos (mul_pos hzp0 hs1) hP0a)
    have t19 := (mul_pos (mul_pos hzp1 hs1) hP0a)
    have t20 := (mul_pos (mul_pos hzp1 hgs2) hP0a)
    have t21 := (mul_pos (mul_pos hs1 hgs2) hP0a)
    have t22 := (mul_pos (mul_pos hzp0 hgs0) hP0b)
    have t23 := (mul_pos (mul_pos hs1 hgs2) hP0b)
    have t24 := (mul_pos (mul_pos hs1 hgs4) hP0b)
    have t25 := (mul_pos (mul_pos hs0 hgs0) hP2a)
    have t26 := (mul_pos (mul_pos hzp1 hgs2) hP2a)
    have t27 := (mul_pos (mul_pos hzp1 hgs4) hP2a)
    have t28 := (mul_pos (mul_pos hs1 hgs4) hP2a)
    have t29 := (mul_pos (mul_pos hzp0 hs1) hP2b)
    have t30 := (mul_pos (mul_pos hzp0 hgs2) hP2b)
    have t31 := (mul_pos (mul_pos hzp0 hgs4) hP2b)
    have t32 := (mul_pos (mul_pos hs0 hgs2) hP2b)
    have t33 := (mul_pos (mul_pos hzp1 hgs0) hP2b)
    have t34 := (mul_pos (mul_pos hs1 hgs4) hP2b)
    have t35 := (mul_pos (mul_pos hzp0 hs0) hP4a)
    have t36 := (mul_pos (mul_pos hzp0 hs1) hP4a)
    have t37 := (mul_pos (mul_pos hzp1 hgs4) hP4a)
    have t38 := (mul_pos (mul_pos hs1 hgs4) hP4a)
    have t39 := (mul_pos hgs0 hP4b)
    have t40 := (mul_pos (mul_pos hzp0 hgs4) hP4b)
    have t41 := (mul_pos (mul_pos hs0 hgs2) hP4b)
    have t42 := (mul_pos (mul_pos hzp1 hs1) hP4b)
    have t43 := (mul_pos (mul_pos hs1 hgs2) hP4b)
    have t44 := (mul_pos (mul_pos hs1 hgs4) hP4b)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44]
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < -1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos (mul_pos hzp0 hgs2) hN0)
    have t1 := (mul_pos (mul_pos hgs0 hgs2) hN0)
    have t2 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t3 := (mul_pos (mul_pos hzp0 hgs0) hU0)
    have t4 := (mul_pos (mul_pos hs1 hgs0) hU0)
    have t5 := (mul_pos (mul_pos hgs0 hgs0) hU0)
    have t6 := (mul_pos (mul_pos hgs0 hgs2) hU0)
    have t7 := (mul_pos (mul_pos hgs2 hgs2) hU0)
    have t8 := (mul_pos (mul_pos hzp0 hs1) hU1)
    have t9 := (mul_pos (mul_pos hzp0 hs1) hP0a)
    have t10 := (mul_pos (mul_pos hs0 hgs0) hP0a)
    have t11 := (mul_pos (mul_pos hzp1 hgs2) hP0a)
    have t12 := (mul_pos (mul_pos hs1 hgs2) hP0a)
    have t13 := (mul_pos (mul_pos hzp0 hs1) hP0b)
    have t14 := (mul_pos (mul_pos hs0 hgs0) hP0b)
    have t15 := (mul_pos (mul_pos hs0 hgs2) hP2a)
    have t16 := (mul_pos (mul_pos hzp1 hgs0) hP2a)
    have t17 := (mul_pos (mul_pos hzp1 hgs2) hP2a)
    have t18 := (mul_pos (mul_pos hs1 hgs2) hP2a)
    have t19 := (mul_pos (mul_pos hs0 hgs0) hP2b)
    have t20 := (mul_pos (mul_pos hs0 hgs2) hP2b)
    have t21 := (mul_pos (mul_pos hzp1 hgs0) hP2b)
    have t22 := mul_eq_zero_of_right ((k 2*x 0^2*z0 - k 3*x 0*x 1*z0) : ℝ) hg4
    have t23 := mul_eq_zero_of_right ((k 4*x 1*z0 - k 5*x 1^2*z0) : ℝ) hg4
    have t24 := mul_eq_zero_of_right ((k 0*x 0*z0^2 - k 1*x 0^2*z0^3) : ℝ) hg4
    have t25 := mul_eq_zero_of_right ((k 2*x 0^2*z0^2 - k 3*x 0*x 1*z0^2) : ℝ) hg4
    have t26 := mul_eq_zero_of_right ((k 0*x 0*z0^3 - k 1*x 0^2*z0^4) : ℝ) hg4
    have t27 := mul_eq_zero_of_right ((k 2*x 0^2*z0^4 - k 3*x 0*x 1*z0^3*z1) : ℝ) hg4
    have t28 := mul_eq_zero_of_right ((k 4*x 1*z0*z1 - k 5*x 1^2*z0*z1) : ℝ) hg4
    have c0_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^3 + k 4*x 1*z0^2*z1) : ℝ) hg4
    have c1_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^4 + k 4*x 1*z0^3*z1 + k 4*x 1*z0^3 - k 4*x 1*z0^2*z1) : ℝ) hg4
    have c2_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^2 + k 4*x 1*z0) : ℝ) hg4
    have c3_4 := mul_eq_zero_of_right ((k 4*x 1*z0^3 - k 4*x 1*z0^2) : ℝ) hg4
    have c4_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^2*z1 + k 4*x 1*z0^2 + k 4*x 1*z0*z1 - k 4*x 1*z0) : ℝ) hg4
    have c5_4 := mul_eq_zero_of_right ((k 4*x 1*z0^4 - 2*k 4*x 1*z0^3 + k 4*x 1*z0^2) : ℝ) hg4
    have c6_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^4 + k 4*x 1*z0^3*z1 + k 4*x 1*z0^3 - k 4*x 1*z0^2*z1) : ℝ) hg4
    have c7_4 := mul_eq_zero_of_right ((k 4*x 1*z0^4 - 2*k 4*x 1*z0^3*z1 + k 4*x 1*z0^2*z1^2) : ℝ) hg4
    have c8_4 := mul_eq_zero_of_right ((-k 4*x 1*z0*z1 + k 4*x 1*z0) : ℝ) hg4
    have c9_4 := mul_eq_zero_of_right ((-k 4*x 1*z0*z1 + k 4*x 1*z0) : ℝ) hg4
    have c10_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^3 + 2*k 4*x 1*z0^2 - k 4*x 1*z0) : ℝ) hg4
    have c11_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^2*z1 + k 4*x 1*z0*z1^2) : ℝ) hg4
    have c12_4 := mul_eq_zero_of_right ((k 4*x 1*z0^2*z1 - k 4*x 1*z0^2 - k 4*x 1*z0*z1^2 + k 4*x 1*z0*z1) : ℝ) hg4
    have c13_4 := mul_eq_zero_of_right ((-k 4*x 1*z0*z1 + k 4*x 1*z0) : ℝ) hg4
    have c14_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^3 + 2*k 4*x 1*z0^2 - k 4*x 1*z0) : ℝ) hg4
    have c15_4 := mul_eq_zero_of_right ((k 4*x 1*z0^3 - k 4*x 1*z0^2*z1 - k 4*x 1*z0^2 + k 4*x 1*z0*z1) : ℝ) hg4
    have c16_4 := mul_eq_zero_of_right ((k 4*x 1*z0^2*z1 - k 4*x 1*z0*z1) : ℝ) hg4
    have c17_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^2*z1 + k 4*x 1*z0*z1^2) : ℝ) hg4
    have c18_4 := mul_eq_zero_of_right ((k 4*x 1*z0^2*z1 - k 4*x 1*z0^2 - k 4*x 1*z0*z1^2 + k 4*x 1*z0*z1) : ℝ) hg4
    have c19_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^3 + 2*k 4*x 1*z0^2 - k 4*x 1*z0) : ℝ) hg4
    have c20_4 := mul_eq_zero_of_right ((k 4*x 1*z0^3 - k 4*x 1*z0^2*z1 - k 4*x 1*z0^2 + k 4*x 1*z0*z1) : ℝ) hg4
    have c21_4 := mul_eq_zero_of_right ((k 4*x 1*z0^2*z1 - k 4*x 1*z0*z1) : ℝ) hg4
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, c0_4, c1_4, c2_4, c3_4, c4_4, c5_4, c6_4, c7_4, c8_4, c9_4, c10_4, c11_4, c12_4, c13_4, c14_4, c15_4, c16_4, c17_4, c18_4, c19_4, c20_4, c21_4]
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < -1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hgs4 : 0 < 1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp0 hs1) hN0)
    have t1 := (mul_pos (mul_pos hzp0 hgs2) hN0)
    have t2 := (mul_pos (mul_pos hzp0 hgs4) hN0)
    have t3 := (mul_pos (mul_pos hs0 hgs0) hN0)
    have t4 := (mul_pos (mul_pos hzp1 hgs2) hN0)
    have t5 := (mul_pos (mul_pos hgs0 hgs0) hN0)
    have t6 := (mul_pos (mul_pos hgs2 hgs2) hN0)
    have t7 := (mul_pos (mul_pos hs0 hgs0) hU0)
    have t8 := (mul_pos (mul_pos hzp1 hgs0) hU0)
    have t9 := (mul_pos (mul_pos hs1 hgs2) hU0)
    have t10 := (mul_pos (mul_pos hzp0 hgs2) hU1)
    have t11 := (mul_pos (mul_pos hgs0 hgs0) hU1)
    have t12 := (mul_pos (mul_pos hgs2 hgs2) hU1)
    have t13 := (mul_pos (mul_pos hzp0 hs0) hP0a)
    have t14 := (mul_pos (mul_pos hs0 hgs2) hP0a)
    have t15 := (mul_pos (mul_pos hzp1 hgs0) hP0a)
    have t16 := (mul_pos (mul_pos hgs0 hgs0) hP0a)
    have t17 := (mul_pos (mul_pos hgs0 hgs2) hP0a)
    have t18 := (mul_pos (mul_pos hgs0 hgs4) hP0a)
    have t19 := (mul_pos (mul_pos hgs2 hgs2) hP0a)
    have t20 := (mul_pos (mul_pos hs1 hgs2) hP0b)
    have t21 := (mul_pos (mul_pos hgs0 hgs2) hP0b)
    have t22 := (mul_pos (mul_pos hgs0 hgs4) hP0b)
    have t23 := (mul_pos (mul_pos hzp0 hs1) hP2a)
    have t24 := (mul_pos (mul_pos hs0 hgs0) hP2a)
    have t25 := (mul_pos (mul_pos hzp1 hgs0) hP2a)
    have t26 := (mul_pos (mul_pos hs1 hgs2) hP2a)
    have t27 := (mul_pos (mul_pos hgs0 hgs0) hP2a)
    have t28 := (mul_pos (mul_pos hgs0 hgs4) hP2a)
    have t29 := (mul_pos (mul_pos hgs2 hgs2) hP2a)
    have t30 := (mul_pos (mul_pos hzp0 hgs0) hP2b)
    have t31 := (mul_pos (mul_pos hs0 hgs0) hP2b)
    have t32 := (mul_pos (mul_pos hgs0 hgs2) hP2b)
    have t33 := (mul_pos (mul_pos hgs2 hgs2) hP2b)
    have t34 := (mul_pos (mul_pos hzp0 hgs2) hP4b)
    have t35 := (mul_pos (mul_pos hgs0 hgs0) hP4b)
    have t36 := (mul_pos (mul_pos hgs2 hgs2) hP4b)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36]
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs4 : 0 < -1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp0 hgs4) hN0)
    have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t2 := (mul_pos (mul_pos hs0 hgs4) hU0)
    have t3 := (mul_pos (mul_pos hzp0 hgs0) hP0a)
    have t4 := (mul_pos (mul_pos hs0 hgs0) hP0a)
    have t5 := (mul_pos (mul_pos hzp1 hs1) hP0a)
    have t6 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg2
    have t7 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 0*x 1) : ℝ) hg2
    have t8 := mul_eq_zero_of_right ((k 0*x 0*z0 - k 1*x 0^2*z0) : ℝ) hg2
    have t9 := mul_eq_zero_of_right ((k 2*x 0^2*z0 - k 3*x 0*x 1*z0) : ℝ) hg2
    have t10 := mul_eq_zero_of_right ((k 0*x 0*z1 - k 1*x 0^2*z1) : ℝ) hg2
    have t11 := mul_eq_zero_of_right ((k 2*x 0^2*z1 - k 3*x 0*x 1*z1) : ℝ) hg2
    have t12 := mul_eq_zero_of_right ((k 0*x 0*z0^2 - k 1*x 0^2*z0^2) : ℝ) hg2
    have t13 := mul_eq_zero_of_right ((k 0*x 0*z0*z1 - k 1*x 0^2*z0*z1) : ℝ) hg2
    have t14 := mul_eq_zero_of_right ((k 2*x 0^2*z0*z1 - k 3*x 0*x 1*z0*z1) : ℝ) hg2
    have t15 := mul_eq_zero_of_right ((k 2*x 0^2*z1^2 - k 3*x 0*x 1*z1^2) : ℝ) hg2
    have c0_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0*z1^2 - k 2*x 0^2*z0*z1) : ℝ) hg2
    have c1_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2 + k 2*x 0^2*z0) : ℝ) hg2
    have c2_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0*z1^2 + k 2*x 0^2*z0*z1 + k 2*x 0^2*z1^2 - k 2*x 0^2*z1) : ℝ) hg2
    have c3_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0^3 - k 2*x 0^2*z0^2) : ℝ) hg2
    have c4_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^3 + 2*k 2*x 0^2*z0^2 - k 2*x 0^2*z0) : ℝ) hg2
    have c5_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z1^2 + k 2*x 0^2*z1) : ℝ) hg2
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, c0_2, c1_2, c2_2, c3_2, c4_2, c5_2]
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have t0 := (mul_pos hzp0 hU1)
    have t1 := mul_eq_zero_of_right ((k 2*x 0^2*z1 - k 3*x 0*x 1*z1) : ℝ) hg2
    have t2 := mul_eq_zero_of_right ((k 2*x 0^2*z0 - k 3*x 0*x 1*z0) : ℝ) hg4
    have t3 := mul_eq_zero_of_right ((k 4*x 1*z0 - k 5*x 1^2*z0) : ℝ) hg4
    have c0_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0) : ℝ) hg2
    have c0_4 := mul_eq_zero_of_right ((k 4*x 1*z0) : ℝ) hg4
    linarith [t0, t1, t2, t3, c0_2, c0_4]
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs4 : 0 < 1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hgs0 hgs0) hN0)
    have t1 := (mul_pos (mul_pos hgs0 hgs4) hN0)
    have t2 := (mul_pos (mul_pos hzp0 hgs0) hN1)
    have t3 := (mul_pos (mul_pos hzp0 hgs4) hN1)
    have t4 := (mul_pos (mul_pos hgs0 hgs0) hU1)
    have t5 := (mul_pos (mul_pos hgs0 hgs4) hU1)
    have t6 := (mul_pos (mul_pos hgs0 hgs0) hP4b)
    have t7 := (mul_pos (mul_pos hgs0 hgs4) hP4b)
    have t8 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg2
    have t9 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 0*x 1) : ℝ) hg2
    have t10 := mul_eq_zero_of_right ((k 4*x 1 - k 5*x 1^2) : ℝ) hg2
    have t11 := mul_eq_zero_of_right ((k 0*x 0*z0 - k 1*x 0^2*z0^2) : ℝ) hg2
    have t12 := mul_eq_zero_of_right ((k 4*x 1*z1 - k 5*x 1^2*z1^2) : ℝ) hg2
    have t13 := mul_eq_zero_of_right ((k 0*x 0*z0 - k 1*x 0^2*z0) : ℝ) hg2
    have t14 := mul_eq_zero_of_right ((k 2*x 0^2*z0 - k 3*x 0*x 1*z0) : ℝ) hg2
    have t15 := mul_eq_zero_of_right ((k 4*x 1*z0 - k 5*x 1^2*z0) : ℝ) hg2
    have t16 := mul_eq_zero_of_right ((k 0*x 0*z0^2 - k 1*x 0^2*z0^3) : ℝ) hg2
    have t17 := mul_eq_zero_of_right ((k 4*x 1*z0*z1 - k 5*x 1^2*z0*z1^2) : ℝ) hg2
    have t18 := mul_eq_zero_of_right ((k 0*x 0*z1 - k 1*x 0^2*z1) : ℝ) hg2
    have t19 := mul_eq_zero_of_right ((k 2*x 0^2*z1 - k 3*x 0*x 1*z1) : ℝ) hg2
    have t20 := mul_eq_zero_of_right ((k 4*x 1*z1 - k 5*x 1^2*z1) : ℝ) hg2
    have t21 := mul_eq_zero_of_right ((k 0*x 0*z0*z1 - k 1*x 0^2*z0^2*z1) : ℝ) hg2
    have t22 := mul_eq_zero_of_right ((k 4*x 1*z1^2 - k 5*x 1^2*z1^3) : ℝ) hg2
    have t23 := mul_eq_zero_of_right ((k 0*x 0*z0^2 - k 1*x 0^2*z0^2) : ℝ) hg2
    have t24 := mul_eq_zero_of_right ((k 2*x 0^2*z0^2 - k 3*x 0*x 1*z0^2) : ℝ) hg2
    have t25 := mul_eq_zero_of_right ((k 0*x 0*z0^3 - k 1*x 0^2*z0^4) : ℝ) hg2
    have t26 := mul_eq_zero_of_right ((k 0*x 0*z0*z1 - k 1*x 0^2*z0*z1) : ℝ) hg2
    have t27 := mul_eq_zero_of_right ((k 2*x 0^2*z0*z1 - k 3*x 0*x 1*z0*z1) : ℝ) hg2
    have t28 := mul_eq_zero_of_right ((k 0*x 0*z0^2*z1 - k 1*x 0^2*z0^3*z1) : ℝ) hg2
    have t29 := mul_eq_zero_of_right ((k 2*x 0^2*z1^2 - k 3*x 0*x 1*z1^2) : ℝ) hg2
    have c0_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0^4 - 2*k 2*x 0^2*z0^3 + k 2*x 0^2*z0^2) : ℝ) hg2
    have c1_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2*z1^2 + k 2*x 0^2*z0^2*z1 + k 2*x 0^2*z0*z1^2 - k 2*x 0^2*z0*z1) : ℝ) hg2
    have c2_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0^3 - k 2*x 0^2*z0^2) : ℝ) hg2
    have c3_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0*z1^2 + k 2*x 0^2*z0*z1) : ℝ) hg2
    have c4_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0^4 - 2*k 2*x 0^2*z0^3 + k 2*x 0^2*z0^2) : ℝ) hg2
    have c5_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2*z1^2 + k 2*x 0^2*z0^2*z1 + k 2*x 0^2*z0*z1^2 - k 2*x 0^2*z0*z1) : ℝ) hg2
    have c6_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0^4 - 2*k 2*x 0^2*z0^3 + k 2*x 0^2*z0^2) : ℝ) hg2
    have c7_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2*z1^2 + k 2*x 0^2*z0^2*z1 + k 2*x 0^2*z0*z1^2 - k 2*x 0^2*z0*z1) : ℝ) hg2
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, c0_2, c1_2, c2_2, c3_2, c4_2, c5_2, c6_2, c7_2]
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < 1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hgs4 : 0 < -1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hs0 hgs4) hN0)
    have t1 := (mul_pos (mul_pos hzp1 hs1) hN0)
    have t2 := (mul_pos (mul_pos hs1 hgs4) hU0)
    have t3 := (mul_pos (mul_pos hzp1 hs1) hN1)
    have t4 := (mul_pos (mul_pos hs1 hgs4) hN1)
    have t5 := (mul_pos (mul_pos hzp1 hgs4) hU1)
    have t6 := (mul_pos (mul_pos hs1 hgs4) hU1)
    have t7 := (mul_pos (mul_pos hzp1 hs1) hP0a)
    have t8 := (mul_pos (mul_pos hzp0 hgs4) hP0b)
    have t9 := (mul_pos (mul_pos hzp1 hgs4) hP0b)
    have t10 := (mul_pos (mul_pos hzp0 hgs4) hP2a)
    have t11 := (mul_pos (mul_pos hzp1 hgs4) hP2a)
    have t12 := (mul_pos (mul_pos hs1 hgs4) hP2a)
    have t13 := (mul_pos (mul_pos hzp1 hs1) hP2b)
    have t14 := (mul_pos (mul_pos hs1 hgs4) hP2b)
    have t15 := (mul_pos (mul_pos hzp1 hs1) hP4a)
    have t16 := (mul_pos (mul_pos hzp1 hgs4) hP4b)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16]
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < 1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos hs1 hU1)
    have t1 := (mul_pos hs1 hP2a)
    have t2 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 0*x 1) : ℝ) hg4
    have t3 := mul_eq_zero_of_right ((k 4*x 1 - k 5*x 1^2) : ℝ) hg4
    have t4 := mul_eq_zero_of_right ((k 2*x 0^2*z0 - k 3*x 0*x 1*z0) : ℝ) hg4
    have t5 := mul_eq_zero_of_right ((k 4*x 1*z1 - k 5*x 1^2*z1) : ℝ) hg4
    have c0_4 := mul_eq_zero_of_right ((-k 4*x 1*z1 + k 4*x 1) : ℝ) hg4
    have c1_4 := mul_eq_zero_of_right ((-k 4*x 1*z1 + k 4*x 1) : ℝ) hg4
    linarith [t0, t1, t2, t3, t4, t5, c0_4, c1_4]
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < 1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hgs4 : 0 < 1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp0 hs0) hN0)
    have t1 := (mul_pos (mul_pos hs0 hgs2) hN0)
    have t2 := (mul_pos (mul_pos hs1 hgs0) hN0)
    have t3 := (mul_pos (mul_pos hs1 hgs0) hU0)
    have t4 := (mul_pos (mul_pos hzp0 hgs4) hU1)
    have t5 := (mul_pos (mul_pos hs1 hgs2) hU1)
    have t6 := (mul_pos (mul_pos hzp0 hs0) hP0a)
    have t7 := (mul_pos (mul_pos hzp0 hgs0) hP0b)
    have t8 := (mul_pos (mul_pos hs0 hgs2) hP0b)
    have t9 := (mul_pos (mul_pos hzp0 hs0) hP2a)
    have t10 := (mul_pos (mul_pos hzp0 hgs0) hP2a)
    have t11 := (mul_pos (mul_pos hzp0 hgs4) hP2a)
    have t12 := (mul_pos (mul_pos hs0 hgs2) hP2a)
    have t13 := (mul_pos (mul_pos hs1 hgs2) hP2a)
    have t14 := (mul_pos (mul_pos hzp0 hs0) hP2b)
    have t15 := (mul_pos (mul_pos hs1 hgs0) hP2b)
    have t16 := (mul_pos (mul_pos hzp0 hs0) hP4b)
    have t17 := (mul_pos (mul_pos hzp1 hgs2) hP4b)
    have t18 := (mul_pos (mul_pos hs1 hgs0) hP4b)
    have t19 := (mul_pos (mul_pos hs1 hgs2) hP4b)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19]
  · have hgs2 : 0 < -1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hgs4 : 0 < -1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := hU0
    have t1 := hP2b
    have t2 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg0
    have t3 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 0*x 1) : ℝ) hg0
    have c0_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    have c1_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    linarith [t0, t1, t2, t3, c0_0, c1_0]
  · have hgs2 : 0 < -1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := hU0
    have t1 := hP2b
    have t2 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg0
    have t3 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 0*x 1) : ℝ) hg0
    have c0_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    have c0_4 := mul_eq_zero_of_right ((k 4*x 1) : ℝ) hg4
    have c1_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    have c1_4 := mul_eq_zero_of_right ((k 4*x 1) : ℝ) hg4
    linarith [t0, t1, t2, t3, c0_0, c0_4, c1_0, c1_4]
  · have hgs2 : 0 < -1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hgs4 : 0 < 1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := hU0
    have t1 := hP2b
    have t2 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg0
    have t3 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 0*x 1) : ℝ) hg0
    have c0_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    have c1_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    linarith [t0, t1, t2, t3, c0_0, c1_0]
  · have hgs4 : 0 < -1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := hU0
    have t1 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg0
    have t2 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 0*x 1) : ℝ) hg0
    have t3 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 0*x 1) : ℝ) hg2
    have c0_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    have c0_2 := mul_eq_zero_of_right ((k 2*x 0^2) : ℝ) hg2
    linarith [t0, t1, t2, t3, c0_0, c0_2]
  · have t0 := hU0
    have t1 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg0
    have t2 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 0*x 1) : ℝ) hg0
    have t3 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 0*x 1) : ℝ) hg2
    have c0_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    have c0_2 := mul_eq_zero_of_right ((k 2*x 0^2) : ℝ) hg2
    have c0_4 := mul_eq_zero_of_right ((k 4*x 1) : ℝ) hg4
    linarith [t0, t1, t2, t3, c0_0, c0_2, c0_4]
  · have hgs4 : 0 < 1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := hU0
    have t1 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg0
    have t2 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 0*x 1) : ℝ) hg0
    have t3 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 0*x 1) : ℝ) hg2
    have c0_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    have c0_2 := mul_eq_zero_of_right ((k 2*x 0^2) : ℝ) hg2
    linarith [t0, t1, t2, t3, c0_0, c0_2]
  · have hgs2 : 0 < 1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hgs4 : 0 < -1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp1 hs1) hN1)
    have t1 := (mul_pos (mul_pos hs1 hgs4) hN1)
    have t2 := (mul_pos (mul_pos hzp1 hgs4) hU1)
    have t3 := (mul_pos (mul_pos hs1 hgs4) hU1)
    have t4 := (mul_pos (mul_pos hzp0 hgs4) hP2a)
    have t5 := (mul_pos (mul_pos hs0 hgs2) hP2a)
    have t6 := (mul_pos (mul_pos hzp1 hgs2) hP2b)
    have t7 := (mul_pos (mul_pos hs1 hgs4) hP2b)
    have t8 := (mul_pos (mul_pos hzp1 hs1) hP4a)
    have t9 := (mul_pos (mul_pos hzp1 hgs4) hP4b)
    have t10 := mul_eq_zero_of_right ((k 2*x 0^2*z0^3 - k 3*x 0*x 1*z0^2*z1) : ℝ) hg0
    have t11 := mul_eq_zero_of_right ((k 2*x 0^2*z0^2*z1 - k 3*x 0*x 1*z0*z1^2) : ℝ) hg0
    have t12 := mul_eq_zero_of_right ((k 2*x 0^2*z0*z1 - k 3*x 0*x 1*z0*z1) : ℝ) hg0
    have c0_0 := mul_eq_zero_of_right ((-k 0*x 0*z1^2 + k 0*x 0*z1) : ℝ) hg0
    have c1_0 := mul_eq_zero_of_right ((-k 0*x 0*z1^3 + 2*k 0*x 0*z1^2 - k 0*x 0*z1) : ℝ) hg0
    have c2_0 := mul_eq_zero_of_right ((k 0*x 0*z1^3 - k 0*x 0*z1^2) : ℝ) hg0
    have c3_0 := mul_eq_zero_of_right ((-k 0*x 0*z1^3 + 2*k 0*x 0*z1^2 - k 0*x 0*z1) : ℝ) hg0
    have c4_0 := mul_eq_zero_of_right ((k 0*x 0*z0*z1^2 - k 0*x 0*z0*z1) : ℝ) hg0
    have c5_0 := mul_eq_zero_of_right ((-k 0*x 0*z0^3 + k 0*x 0*z0^2*z1 + k 0*x 0*z0^2 - k 0*x 0*z0*z1) : ℝ) hg0
    have c6_0 := mul_eq_zero_of_right ((k 0*x 0*z0^2*z1 - k 0*x 0*z0*z1^2) : ℝ) hg0
    have c7_0 := mul_eq_zero_of_right ((-k 0*x 0*z1^3 + 2*k 0*x 0*z1^2 - k 0*x 0*z1) : ℝ) hg0
    have c8_0 := mul_eq_zero_of_right ((-k 0*x 0*z1^2 + k 0*x 0*z1) : ℝ) hg0
    have c9_0 := mul_eq_zero_of_right ((k 0*x 0*z1^3 - k 0*x 0*z1^2) : ℝ) hg0
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, c0_0, c1_0, c2_0, c3_0, c4_0, c5_0, c6_0, c7_0, c8_0, c9_0]
  · have hgs2 : 0 < 1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos hzp0 hU1)
    have t1 := (mul_pos hzp0 hP2a)
    have t2 := mul_eq_zero_of_right ((k 2*x 0^2*z1 - k 3*x 0*x 1*z1) : ℝ) hg0
    have t3 := mul_eq_zero_of_right ((k 4*x 1*z0 - k 5*x 1^2*z0) : ℝ) hg4
    have c0_0 := mul_eq_zero_of_right ((k 0*x 0*z0) : ℝ) hg0
    have c0_4 := mul_eq_zero_of_right ((k 4*x 1*z0) : ℝ) hg4
    have c1_0 := mul_eq_zero_of_right ((k 0*x 0*z0) : ℝ) hg0
    have c1_4 := mul_eq_zero_of_right ((k 4*x 1*z0) : ℝ) hg4
    linarith [t0, t1, t2, t3, c0_0, c0_4, c1_0, c1_4]
  · have hgs2 : 0 < 1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hgs4 : 0 < 1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos hzp0 hU1)
    have t1 := (mul_pos hzp0 hP2a)
    have t2 := (mul_pos hzp0 hP4b)
    have t3 := mul_eq_zero_of_right ((k 2*x 0^2*z1 - k 3*x 0*x 1*z1) : ℝ) hg0
    have c0_0 := mul_eq_zero_of_right ((k 0*x 0*z0) : ℝ) hg0
    have c1_0 := mul_eq_zero_of_right ((k 0*x 0*z0) : ℝ) hg0
    have c2_0 := mul_eq_zero_of_right ((k 0*x 0*z0) : ℝ) hg0
    linarith [t0, t1, t2, t3, c0_0, c1_0, c2_0]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < -1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hgs4 : 0 < -1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp1 hgs4) hU0)
    have t1 := (mul_pos (mul_pos hzp1 hgs4) hN1)
    have t2 := (mul_pos (mul_pos hzp1 hs1) hU1)
    have t3 := (mul_pos (mul_pos hzp1 hgs4) hP0b)
    have t4 := (mul_pos (mul_pos hzp1 hgs4) hP2a)
    have t5 := (mul_pos (mul_pos hs1 hgs4) hP2a)
    have t6 := (mul_pos (mul_pos hzp0 hgs4) hP4a)
    have t7 := (mul_pos (mul_pos hs0 hgs4) hP4a)
    have t8 := (mul_pos (mul_pos hzp1 hs1) hP4b)
    have t9 := (mul_pos (mul_pos hs1 hgs4) hP4b)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < -1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos hzp1 hU0)
    have t1 := (mul_pos hzp1 hP0b)
    have t2 := (mul_pos hzp1 hP2a)
    have t3 := mul_eq_zero_of_right ((k 2*x 0^2*z0 - k 3*x 0*x 1*z0) : ℝ) hg4
    have c0_4 := mul_eq_zero_of_right ((k 4*x 1*z1) : ℝ) hg4
    have c1_4 := mul_eq_zero_of_right ((k 4*x 1*z1) : ℝ) hg4
    have c2_4 := mul_eq_zero_of_right ((k 4*x 1*z1) : ℝ) hg4
    linarith [t0, t1, t2, t3, c0_4, c1_4, c2_4]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < -1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hgs4 : 0 < 1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp0 hgs2) hU0)
    have t1 := (mul_pos (mul_pos hzp0 hgs4) hU0)
    have t2 := (mul_pos (mul_pos hzp1 hgs2) hU0)
    have t3 := (mul_pos (mul_pos hgs2 hgs2) hU0)
    have t4 := (mul_pos (mul_pos hzp0 hgs0) hU1)
    have t5 := (mul_pos (mul_pos hgs2 hgs2) hU1)
    have t6 := (mul_pos (mul_pos hzp0 hgs0) hP0b)
    have t7 := (mul_pos (mul_pos hzp0 hgs2) hP0b)
    have t8 := (mul_pos (mul_pos hs0 hgs2) hP0b)
    have t9 := (mul_pos (mul_pos hzp1 hgs2) hP0b)
    have t10 := (mul_pos (mul_pos hgs2 hgs2) hP0b)
    have t11 := (mul_pos (mul_pos hs1 hgs2) hP2a)
    have t12 := (mul_pos (mul_pos hs0 hgs2) hP2b)
    have t13 := (mul_pos (mul_pos hzp1 hgs2) hP2b)
    have t14 := (mul_pos (mul_pos hzp0 hgs0) hP4b)
    have t15 := (mul_pos (mul_pos hgs2 hgs2) hP4b)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs4 : 0 < -1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp0 hgs4) hN0)
    have t1 := (mul_pos (mul_pos hzp1 hgs0) hN0)
    have t2 := (mul_pos (mul_pos hgs0 hgs0) hN0)
    have t3 := (mul_pos (mul_pos hs0 hgs4) hU0)
    have t4 := (mul_pos (mul_pos hgs0 hgs4) hU0)
    have t5 := (mul_pos (mul_pos hgs0 hgs0) hN1)
    have t6 := (mul_pos (mul_pos hgs0 hgs4) hN1)
    have t7 := (mul_pos (mul_pos hzp0 hgs0) hP0a)
    have t8 := (mul_pos (mul_pos hzp1 hgs4) hP0a)
    have t9 := (mul_pos (mul_pos hs1 hgs4) hP0a)
    have t10 := (mul_pos (mul_pos hgs0 hgs0) hP0b)
    have t11 := (mul_pos (mul_pos hgs0 hgs4) hP0b)
    have t12 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg2
    have t13 := mul_eq_zero_of_right ((k 4*x 1 - k 5*x 1^2) : ℝ) hg2
    have t14 := mul_eq_zero_of_right ((k 0*x 0*z0 - k 1*x 0^2*z0^2) : ℝ) hg2
    have t15 := mul_eq_zero_of_right ((k 4*x 1*z1 - k 5*x 1^2*z1^2) : ℝ) hg2
    have t16 := mul_eq_zero_of_right ((k 0*x 0*z0 - k 1*x 0^2*z0) : ℝ) hg2
    have t17 := mul_eq_zero_of_right ((k 4*x 1*z0 - k 5*x 1^2*z0) : ℝ) hg2
    have t18 := mul_eq_zero_of_right ((k 0*x 0*z0^2 - k 1*x 0^2*z0^3) : ℝ) hg2
    have t19 := mul_eq_zero_of_right ((k 4*x 1*z0*z1 - k 5*x 1^2*z0*z1^2) : ℝ) hg2
    have t20 := mul_eq_zero_of_right ((k 0*x 0*z1 - k 1*x 0^2*z1) : ℝ) hg2
    have t21 := mul_eq_zero_of_right ((k 2*x 0^2*z1 - k 3*x 0*x 1*z1) : ℝ) hg2
    have t22 := mul_eq_zero_of_right ((k 4*x 1*z1 - k 5*x 1^2*z1) : ℝ) hg2
    have t23 := mul_eq_zero_of_right ((k 4*x 1*z1^2 - k 5*x 1^2*z1^3) : ℝ) hg2
    have t24 := mul_eq_zero_of_right ((k 0*x 0*z0^2 - k 1*x 0^2*z0^2) : ℝ) hg2
    have t25 := mul_eq_zero_of_right ((k 4*x 1*z0^2 - k 5*x 1^2*z0^2) : ℝ) hg2
    have t26 := mul_eq_zero_of_right ((k 4*x 1*z0^2*z1 - k 5*x 1^2*z0^2*z1^2) : ℝ) hg2
    have t27 := mul_eq_zero_of_right ((k 0*x 0*z0*z1 - k 1*x 0^2*z0*z1) : ℝ) hg2
    have t28 := mul_eq_zero_of_right ((k 2*x 0^2*z0*z1 - k 3*x 0*x 1*z0*z1) : ℝ) hg2
    have t29 := mul_eq_zero_of_right ((k 4*x 1*z0*z1 - k 5*x 1^2*z0*z1) : ℝ) hg2
    have t30 := mul_eq_zero_of_right ((k 4*x 1*z0*z1^2 - k 5*x 1^2*z0*z1^3) : ℝ) hg2
    have t31 := mul_eq_zero_of_right ((k 2*x 0^2*z1^2 - k 3*x 0*x 1*z1^2) : ℝ) hg2
    have c0_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0*z1^2 - k 2*x 0^2*z0*z1) : ℝ) hg2
    have c1_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2*z1 + k 2*x 0^2*z0*z1) : ℝ) hg2
    have c2_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0^4 - 2*k 2*x 0^2*z0^3 + k 2*x 0^2*z0^2) : ℝ) hg2
    have c3_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0*z1^2 + k 2*x 0^2*z0*z1 + k 2*x 0^2*z1^2 - k 2*x 0^2*z1) : ℝ) hg2
    have c4_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2*z1^2 + k 2*x 0^2*z0^2*z1 + k 2*x 0^2*z0*z1^2 - k 2*x 0^2*z0*z1) : ℝ) hg2
    have c5_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0^4 - 2*k 2*x 0^2*z0^3 + k 2*x 0^2*z0^2) : ℝ) hg2
    have c6_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2*z1^2 + k 2*x 0^2*z0^2*z1 + k 2*x 0^2*z0*z1^2 - k 2*x 0^2*z0*z1) : ℝ) hg2
    have c7_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^3 + k 2*x 0^2*z0^2) : ℝ) hg2
    have c8_2 := mul_eq_zero_of_right ((k 2*x 0^2*z1^3 - k 2*x 0^2*z1^2) : ℝ) hg2
    have c9_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z1^3 + 2*k 2*x 0^2*z1^2 - k 2*x 0^2*z1) : ℝ) hg2
    have c10_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0^4 - 2*k 2*x 0^2*z0^3 + k 2*x 0^2*z0^2) : ℝ) hg2
    have c11_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2*z1^2 + k 2*x 0^2*z0^2*z1 + k 2*x 0^2*z0*z1^2 - k 2*x 0^2*z0*z1) : ℝ) hg2
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, c0_2, c1_2, c2_2, c3_2, c4_2, c5_2, c6_2, c7_2, c8_2, c9_2, c10_2, c11_2]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have t0 := (mul_pos hzp0 hU1)
    have t1 := mul_eq_zero_of_right ((k 2*x 0^2*z1 - k 3*x 0*x 1*z1) : ℝ) hg2
    have t2 := mul_eq_zero_of_right ((k 2*x 0^2*z0 - k 3*x 0*x 1*z0) : ℝ) hg4
    have t3 := mul_eq_zero_of_right ((k 4*x 1*z0 - k 5*x 1^2*z0) : ℝ) hg4
    have c0_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0) : ℝ) hg2
    have c0_4 := mul_eq_zero_of_right ((k 4*x 1*z0) : ℝ) hg4
    linarith [t0, t1, t2, t3, c0_2, c0_4]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs4 : 0 < 1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos hgs0 hU0)
    have t1 := (mul_pos hgs0 hU1)
    have t2 := (mul_pos hgs0 hP0b)
    have t3 := (mul_pos hgs0 hP4b)
    have t4 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 0*x 1) : ℝ) hg2
    have t5 := mul_eq_zero_of_right ((k 2*x 0^2*z0 - k 3*x 0*x 1*z0) : ℝ) hg2
    have c0_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2 + k 2*x 0^2*z0) : ℝ) hg2
    have c1_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2 + k 2*x 0^2*z0) : ℝ) hg2
    have c2_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2 + k 2*x 0^2*z0) : ℝ) hg2
    have c3_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2 + k 2*x 0^2*z0) : ℝ) hg2
    linarith [t0, t1, t2, t3, t4, t5, c0_2, c1_2, c2_2, c3_2]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < 1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hgs4 : 0 < -1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp0 hgs4) hP0a)
    have t1 := (mul_pos (mul_pos hzp1 hgs0) hP0a)
    have t2 := (mul_pos (mul_pos hzp1 hgs2) hP0a)
    linarith [t0, t1, t2]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < 1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos hs1 hU1)
    have t1 := (mul_pos hs1 hP2a)
    have t2 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 0*x 1) : ℝ) hg4
    have t3 := mul_eq_zero_of_right ((k 4*x 1 - k 5*x 1^2) : ℝ) hg4
    have t4 := mul_eq_zero_of_right ((k 2*x 0^2*z0 - k 3*x 0*x 1*z0) : ℝ) hg4
    have t5 := mul_eq_zero_of_right ((k 4*x 1*z1 - k 5*x 1^2*z1) : ℝ) hg4
    have c0_4 := mul_eq_zero_of_right ((-k 4*x 1*z1 + k 4*x 1) : ℝ) hg4
    have c1_4 := mul_eq_zero_of_right ((-k 4*x 1*z1 + k 4*x 1) : ℝ) hg4
    linarith [t0, t1, t2, t3, t4, t5, c0_4, c1_4]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < 1 * ((z0^2 - z0*z1) : ℝ) := by linarith
    have hgs4 : 0 < 1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hgs0 hgs4) hU0)
    have t1 := (mul_pos (mul_pos hs1 hgs2) hU1)
    have t2 := (mul_pos (mul_pos hgs0 hgs4) hU1)
    have t3 := (mul_pos (mul_pos hgs0 hgs4) hP0b)
    have t4 := (mul_pos (mul_pos hs1 hgs2) hP2a)
    have t5 := (mul_pos (mul_pos hgs0 hgs0) hP4b)
    have t6 := (mul_pos (mul_pos hgs0 hgs2) hP4b)
    have t7 := (mul_pos (mul_pos hgs2 hgs2) hP4b)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7]

set_option maxHeartbeats 20000000 in
theorem case_127_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0 - k 3*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0 - k 3*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0 + k 3*x 0*x 1) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp2)
  linarith [t0, t1, t2, t3, t4]

set_option maxHeartbeats 20000000 in
theorem case_127_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp2)
  have t5 := (mul_pos (mul_pos hzp0 hs1) hkp3)
  linarith [t0, t1, t2, t3, t4, t5]

set_option maxHeartbeats 20000000 in
theorem case_127_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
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

theorem atmostone_127 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![0, 1]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_127_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_127_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_127_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_127_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_127_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_127_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_127_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_127_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_128_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((-z0^2 + z0) : ℝ) 0 with hg0 | hg0 | hg0 <;> rcases lt_trichotomy ((z0^2 - z1^2) : ℝ) 0 with hg2 | hg2 | hg2 <;> rcases lt_trichotomy ((-z1^2 + z1) : ℝ) 0 with hg4 | hg4 | hg4
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < -1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hgs4 : 0 < -1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp0 hs1) hN0)
    have t1 := (mul_pos (mul_pos hzp0 hgs4) hN0)
    have t2 := (mul_pos (mul_pos hs1 hgs0) hN0)
    have t3 := (mul_pos (mul_pos hzp0 hgs0) hU0)
    have t4 := (mul_pos (mul_pos hzp0 hgs2) hU0)
    have t5 := (mul_pos (mul_pos hs0 hgs0) hU0)
    have t6 := (mul_pos (mul_pos hzp1 hs1) hU0)
    have t7 := (mul_pos (mul_pos hzp1 hgs4) hU0)
    have t8 := (mul_pos (mul_pos hzp0 hs1) hN1)
    have t9 := (mul_pos (mul_pos hzp0 hgs0) hN1)
    have t10 := (mul_pos (mul_pos hzp0 hgs4) hN1)
    have t11 := (mul_pos (mul_pos hs0 hgs0) hN1)
    have t12 := (mul_pos (mul_pos hzp1 hgs4) hN1)
    have t13 := (mul_pos (mul_pos hs1 hgs2) hN1)
    have t14 := (mul_pos (mul_pos hzp0 hs1) hU1)
    have t15 := (mul_pos (mul_pos hzp0 hgs0) hU1)
    have t16 := (mul_pos (mul_pos hzp0 hgs2) hU1)
    have t17 := (mul_pos (mul_pos hzp1 hs1) hU1)
    have t18 := (mul_pos (mul_pos hs1 hgs0) hU1)
    have t19 := (mul_pos (mul_pos hzp0 hs1) hP0a)
    have t20 := (mul_pos (mul_pos hzp0 hgs0) hP0a)
    have t21 := (mul_pos (mul_pos hzp0 hgs2) hP0a)
    have t22 := (mul_pos (mul_pos hs0 hgs4) hP0a)
    have t23 := (mul_pos (mul_pos hzp1 hgs0) hP0a)
    have t24 := (mul_pos (mul_pos hs1 hgs0) hP0a)
    have t25 := (mul_pos (mul_pos hs0 hgs4) hP0b)
    have t26 := (mul_pos (mul_pos hzp1 hs1) hP0b)
    have t27 := (mul_pos (mul_pos hs1 hgs2) hP0b)
    have t28 := (mul_pos (mul_pos hzp1 hgs0) hP2a)
    have t29 := (mul_pos (mul_pos hs1 hgs4) hP2b)
    have t30 := (mul_pos (mul_pos hzp0 hgs0) hP4a)
    have t31 := (mul_pos (mul_pos hzp0 hgs2) hP4a)
    have t32 := (mul_pos (mul_pos hs0 hgs4) hP4a)
    have t33 := (mul_pos (mul_pos hzp1 hgs0) hP4a)
    have t34 := (mul_pos (mul_pos hs1 hgs0) hP4a)
    have t35 := (mul_pos (mul_pos hzp0 hs1) hP4b)
    have t36 := (mul_pos (mul_pos hzp0 hgs0) hP4b)
    have t37 := (mul_pos (mul_pos hs0 hgs0) hP4b)
    have t38 := (mul_pos (mul_pos hs0 hgs4) hP4b)
    have t39 := (mul_pos (mul_pos hzp1 hs1) hP4b)
    have t40 := (mul_pos (mul_pos hs1 hgs2) hP4b)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40]
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < -1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos (mul_pos hzp0 hs1) hN0)
    have t1 := (mul_pos (mul_pos hzp0 hgs0) hN0)
    have t2 := (mul_pos (mul_pos hzp0 hgs2) hN0)
    have t3 := (mul_pos (mul_pos hs1 hgs0) hN0)
    have t4 := (mul_pos (mul_pos hgs0 hgs2) hN0)
    have t5 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t6 := (mul_pos (mul_pos hs1 hgs0) hU0)
    have t7 := (mul_pos (mul_pos hs1 hgs2) hU0)
    have t8 := (mul_pos (mul_pos hgs0 hgs0) hU0)
    have t9 := (mul_pos (mul_pos hzp0 hs0) hU1)
    have t10 := (mul_pos (mul_pos hzp0 hs0) hP0a)
    have t11 := (mul_pos (mul_pos hs0 hgs0) hP0a)
    have t12 := (mul_pos (mul_pos hzp0 hs1) hP0b)
    have t13 := (mul_pos (mul_pos hzp0 hgs0) hP0b)
    have t14 := (mul_pos (mul_pos hs0 hgs0) hP0b)
    have t15 := (mul_pos (mul_pos hs0 hgs0) hP2a)
    have t16 := (mul_pos (mul_pos hzp0 hgs0) hP2b)
    have t17 := (mul_pos (mul_pos hzp0 hgs2) hP2b)
    have t18 := mul_eq_zero_of_right ((k 2*x 0^2*z0 - k 3*x 1^2*z0) : ℝ) hg4
    have t19 := mul_eq_zero_of_right ((k 4*x 1*z0 - k 5*x 1^2*z0) : ℝ) hg4
    have t20 := mul_eq_zero_of_right ((k 2*x 0^2*z0^3 - k 3*x 1^2*z0*z1^2) : ℝ) hg4
    have t21 := mul_eq_zero_of_right ((k 0*x 0*z0*z1 - k 1*x 0^2*z0^2*z1) : ℝ) hg4
    have t22 := mul_eq_zero_of_right ((k 2*x 0^2*z0^2*z1 - k 3*x 1^2*z1^3) : ℝ) hg4
    have t23 := mul_eq_zero_of_right ((k 0*x 0*z0^2 - k 1*x 0^2*z0^2) : ℝ) hg4
    have t24 := mul_eq_zero_of_right ((k 2*x 0^2*z0^2 - k 3*x 1^2*z0^2) : ℝ) hg4
    have t25 := mul_eq_zero_of_right ((k 4*x 1*z0^2 - k 5*x 1^2*z0^2) : ℝ) hg4
    have t26 := mul_eq_zero_of_right ((k 0*x 0*z0^3 - k 1*x 0^2*z0^4) : ℝ) hg4
    have t27 := mul_eq_zero_of_right ((k 2*x 0^2*z0^4 - k 3*x 1^2*z0^2*z1^2) : ℝ) hg4
    have t28 := mul_eq_zero_of_right ((k 0*x 0*z0*z1 - k 1*x 0^2*z0*z1) : ℝ) hg4
    have t29 := mul_eq_zero_of_right ((k 2*x 0^2*z0*z1 - k 3*x 1^2*z0*z1) : ℝ) hg4
    have c0_4 := mul_eq_zero_of_right ((-k 4*x 1*z0*z1 + k 4*x 1*z0) : ℝ) hg4
    have c1_4 := mul_eq_zero_of_right ((k 4*x 1*z0^3 - k 4*x 1*z0^2) : ℝ) hg4
    have c2_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^3 + k 4*x 1*z0*z1^2) : ℝ) hg4
    have c3_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^2*z1 + k 4*x 1*z0^2 + k 4*x 1*z0*z1 - k 4*x 1*z0) : ℝ) hg4
    have c4_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^4 + k 4*x 1*z0^3 + k 4*x 1*z0^2*z1^2 - k 4*x 1*z0*z1^2) : ℝ) hg4
    have c5_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^2 + k 4*x 1*z0) : ℝ) hg4
    have c6_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^2*z1 + k 4*x 1*z0^2 + k 4*x 1*z0*z1 - k 4*x 1*z0) : ℝ) hg4
    have c7_4 := mul_eq_zero_of_right ((k 4*x 1*z0^2*z1 - k 4*x 1*z0^2 - k 4*x 1*z1^3 + k 4*x 1*z1^2) : ℝ) hg4
    have c8_4 := mul_eq_zero_of_right ((k 4*x 1*z0^4 - 2*k 4*x 1*z0^3 + k 4*x 1*z0^2) : ℝ) hg4
    have c9_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^2 + k 4*x 1*z0) : ℝ) hg4
    have c10_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^2 + k 4*x 1*z0) : ℝ) hg4
    have c11_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^3 + 2*k 4*x 1*z0^2 - k 4*x 1*z0) : ℝ) hg4
    have c12_4 := mul_eq_zero_of_right ((-k 4*x 1*z0*z1 + k 4*x 1*z0) : ℝ) hg4
    have c13_4 := mul_eq_zero_of_right ((k 4*x 1*z0^3 - k 4*x 1*z0^2) : ℝ) hg4
    have c14_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^3 + 2*k 4*x 1*z0^2 - k 4*x 1*z0) : ℝ) hg4
    have c15_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^3 + 2*k 4*x 1*z0^2 - k 4*x 1*z0) : ℝ) hg4
    have c16_4 := mul_eq_zero_of_right ((k 4*x 1*z0^3 - k 4*x 1*z0^2) : ℝ) hg4
    have c17_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^3 + k 4*x 1*z0*z1^2) : ℝ) hg4
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, c0_4, c1_4, c2_4, c3_4, c4_4, c5_4, c6_4, c7_4, c8_4, c9_4, c10_4, c11_4, c12_4, c13_4, c14_4, c15_4, c16_4, c17_4]
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < -1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hgs4 : 0 < 1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp0 hgs0) hN0)
    have t1 := (mul_pos (mul_pos hzp0 hgs4) hN0)
    have t2 := (mul_pos (mul_pos hgs0 hgs4) hN0)
    have t3 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t4 := (mul_pos (mul_pos hzp1 hgs0) hU0)
    have t5 := (mul_pos (mul_pos hgs0 hgs4) hU0)
    have t6 := (mul_pos (mul_pos hzp0 hgs0) hN1)
    have t7 := (mul_pos (mul_pos hgs0 hgs0) hN1)
    have t8 := (mul_pos (mul_pos hgs0 hgs2) hN1)
    have t9 := (mul_pos (mul_pos hgs0 hgs4) hN1)
    have t10 := (mul_pos (mul_pos hzp0 hs0) hU1)
    have t11 := (mul_pos (mul_pos hzp0 hgs0) hU1)
    have t12 := (mul_pos (mul_pos hgs0 hgs4) hU1)
    have t13 := (mul_pos (mul_pos hzp0 hgs0) hP0a)
    have t14 := (mul_pos (mul_pos hzp0 hgs4) hP0a)
    have t15 := (mul_pos (mul_pos hs1 hgs0) hP0a)
    have t16 := (mul_pos (mul_pos hgs0 hgs0) hP0a)
    have t17 := (mul_pos (mul_pos hgs0 hgs2) hP0a)
    have t18 := (mul_pos (mul_pos hgs0 hgs4) hP0a)
    have t19 := (mul_pos (mul_pos hzp0 hs0) hP0b)
    have t20 := (mul_pos (mul_pos hzp0 hs1) hP0b)
    have t21 := (mul_pos (mul_pos hzp0 hgs2) hP0b)
    have t22 := (mul_pos (mul_pos hs1 hgs0) hP0b)
    have t23 := (mul_pos (mul_pos hgs0 hgs0) hP0b)
    have t24 := (mul_pos (mul_pos hgs0 hgs2) hP0b)
    have t25 := (mul_pos (mul_pos hgs0 hgs0) hP2a)
    have t26 := (mul_pos (mul_pos hgs0 hgs2) hP2a)
    have t27 := (mul_pos (mul_pos hgs0 hgs4) hP2a)
    have t28 := (mul_pos (mul_pos hzp0 hgs4) hP2b)
    have t29 := (mul_pos (mul_pos hzp0 hs0) hP4a)
    have t30 := (mul_pos (mul_pos hzp0 hgs0) hP4a)
    have t31 := (mul_pos (mul_pos hgs0 hgs0) hP4a)
    have t32 := (mul_pos (mul_pos hgs0 hgs2) hP4a)
    have t33 := (mul_pos (mul_pos hgs0 hgs4) hP4a)
    have t34 := (mul_pos (mul_pos hzp0 hgs0) hP4b)
    have t35 := (mul_pos (mul_pos hzp1 hgs0) hP4b)
    have t36 := (mul_pos (mul_pos hgs0 hgs4) hP4b)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36]
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs4 : 0 < -1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos hgs0 hU1)
    have t1 := (mul_pos (mul_pos hzp0 hs0) hU1)
    have c0_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0^2 - k 2*x 0^2*z0) : ℝ) hg2
    have c1_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2 + k 2*x 0^2*z0) : ℝ) hg2
    linarith [t0, t1, c0_2, c1_2]
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have t0 := hU1
    have t1 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 1^2) : ℝ) hg4
    have t2 := mul_eq_zero_of_right ((k 4*x 1 - k 5*x 1^2) : ℝ) hg4
    have c0_2 := mul_eq_zero_of_right ((k 2*x 0^2) : ℝ) hg2
    have c0_4 := mul_eq_zero_of_right ((k 4*x 1) : ℝ) hg4
    linarith [t0, t1, t2, c0_2, c0_4]
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs4 : 0 < 1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp0 hs0) hN0)
    have t1 := (mul_pos (mul_pos hzp0 hgs0) hN0)
    have t2 := (mul_pos (mul_pos hs1 hgs0) hN0)
    have t3 := (mul_pos (mul_pos hgs0 hgs0) hN0)
    have t4 := (mul_pos (mul_pos hgs0 hgs4) hN0)
    have t5 := (mul_pos (mul_pos hzp0 hs0) hN1)
    have t6 := (mul_pos (mul_pos hzp0 hgs0) hN1)
    have t7 := (mul_pos (mul_pos hs1 hgs0) hN1)
    have t8 := (mul_pos (mul_pos hgs0 hgs0) hN1)
    have t9 := (mul_pos (mul_pos hgs0 hgs4) hN1)
    have t10 := mul_eq_zero_of_right ((k 0*x 0*z0 - k 1*x 0^2*z0) : ℝ) hg2
    have t11 := mul_eq_zero_of_right ((k 4*x 1*z0 - k 5*x 1^2*z0) : ℝ) hg2
    have t12 := mul_eq_zero_of_right ((k 0*x 0*z0^2 - k 1*x 0^2*z0^3) : ℝ) hg2
    have t13 := mul_eq_zero_of_right ((k 4*x 1*z0*z1 - k 5*x 1^2*z0*z1^2) : ℝ) hg2
    have t14 := mul_eq_zero_of_right ((k 0*x 0*z0^2 - k 1*x 0^2*z0^2) : ℝ) hg2
    have t15 := mul_eq_zero_of_right ((k 4*x 1*z0^2 - k 5*x 1^2*z0^2) : ℝ) hg2
    have t16 := mul_eq_zero_of_right ((k 0*x 0*z0^3 - k 1*x 0^2*z0^4) : ℝ) hg2
    have t17 := mul_eq_zero_of_right ((k 4*x 1*z0^2*z1 - k 5*x 1^2*z0^2*z1^2) : ℝ) hg2
    have c0_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2 + k 2*x 0^2*z0) : ℝ) hg2
    have c1_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0^3 - k 2*x 0^2*z0^2) : ℝ) hg2
    have c2_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2*z1 + k 2*x 0^2*z0^2 + k 2*x 0^2*z0*z1 - k 2*x 0^2*z0) : ℝ) hg2
    have c3_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0^4 - 2*k 2*x 0^2*z0^3 + k 2*x 0^2*z0^2) : ℝ) hg2
    have c4_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2*z1^2 + k 2*x 0^2*z0^2*z1 + k 2*x 0^2*z0*z1^2 - k 2*x 0^2*z0*z1) : ℝ) hg2
    have c5_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2 + k 2*x 0^2*z0) : ℝ) hg2
    have c6_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0^3 - k 2*x 0^2*z0^2) : ℝ) hg2
    have c7_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2*z1 + k 2*x 0^2*z0^2 + k 2*x 0^2*z0*z1 - k 2*x 0^2*z0) : ℝ) hg2
    have c8_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0^4 - 2*k 2*x 0^2*z0^3 + k 2*x 0^2*z0^2) : ℝ) hg2
    have c9_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2*z1^2 + k 2*x 0^2*z0^2*z1 + k 2*x 0^2*z0*z1^2 - k 2*x 0^2*z0*z1) : ℝ) hg2
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, c0_2, c1_2, c2_2, c3_2, c4_2, c5_2, c6_2, c7_2, c8_2, c9_2]
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < 1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hgs4 : 0 < -1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp0 hgs0) hN0)
    have t1 := (mul_pos (mul_pos hs0 hgs4) hN0)
    have t2 := (mul_pos (mul_pos hzp1 hs1) hN0)
    have t3 := (mul_pos (mul_pos hzp1 hgs0) hN0)
    have t4 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t5 := (mul_pos (mul_pos hzp0 hgs0) hU0)
    have t6 := (mul_pos (mul_pos hs0 hzp1) hU0)
    have t7 := (mul_pos (mul_pos hs0 hgs2) hU0)
    have t8 := (mul_pos (mul_pos hzp1 hgs0) hU0)
    have t9 := (mul_pos (mul_pos hzp1 hgs4) hU0)
    have t10 := (mul_pos (mul_pos hzp0 hs0) hN1)
    have t11 := (mul_pos (mul_pos hzp0 hgs0) hN1)
    have t12 := (mul_pos (mul_pos hs0 hgs2) hN1)
    have t13 := (mul_pos (mul_pos hzp1 hgs4) hN1)
    have t14 := (mul_pos (mul_pos hs1 hgs0) hN1)
    have t15 := (mul_pos (mul_pos hzp0 hs0) hU1)
    have t16 := (mul_pos (mul_pos hzp0 hgs0) hU1)
    have t17 := (mul_pos (mul_pos hzp0 hgs4) hU1)
    have t18 := (mul_pos (mul_pos hzp1 hs1) hU1)
    have t19 := (mul_pos (mul_pos hzp1 hgs0) hU1)
    have t20 := (mul_pos (mul_pos hs1 hgs4) hU1)
    have t21 := (mul_pos (mul_pos hzp0 hgs0) hP0a)
    have t22 := (mul_pos (mul_pos hs0 hgs2) hP0a)
    have t23 := (mul_pos (mul_pos hs0 hgs4) hP0a)
    have t24 := (mul_pos (mul_pos hzp1 hs1) hP0a)
    have t25 := (mul_pos (mul_pos hzp1 hgs0) hP0a)
    have t26 := (mul_pos (mul_pos hs1 hgs0) hP0a)
    have t27 := (mul_pos (mul_pos hzp0 hs0) hP0b)
    have t28 := (mul_pos (mul_pos hs0 hgs0) hP0b)
    have t29 := (mul_pos (mul_pos hs0 hgs4) hP0b)
    have t30 := (mul_pos (mul_pos hs1 hgs0) hP0b)
    have t31 := (mul_pos (mul_pos hs1 hgs4) hP0b)
    have t32 := (mul_pos (mul_pos hs0 hgs2) hP2a)
    have t33 := (mul_pos (mul_pos hs0 hgs4) hP2a)
    have t34 := (mul_pos (mul_pos hzp1 hgs2) hP2a)
    have t35 := (mul_pos (mul_pos hzp1 hgs4) hP2a)
    have t36 := (mul_pos (mul_pos hzp0 hgs4) hP2b)
    have t37 := (mul_pos (mul_pos hzp1 hgs2) hP2b)
    have t38 := (mul_pos (mul_pos hs1 hgs0) hP2b)
    have t39 := (mul_pos (mul_pos hzp0 hs0) hP4a)
    have t40 := (mul_pos (mul_pos hzp0 hgs4) hP4a)
    have t41 := (mul_pos (mul_pos hs0 hgs4) hP4a)
    have t42 := (mul_pos (mul_pos hzp1 hgs2) hP4a)
    have t43 := (mul_pos (mul_pos hzp1 hgs4) hP4a)
    have t44 := (mul_pos (mul_pos hs1 hgs0) hP4a)
    have t45 := (mul_pos (mul_pos hs0 hzp1) hP4b)
    have t46 := (mul_pos (mul_pos hs0 hgs0) hP4b)
    have t47 := (mul_pos (mul_pos hs0 hgs4) hP4b)
    have t48 := (mul_pos (mul_pos hs1 hgs0) hP4b)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48]
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < 1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := hU1
    have t1 := hP2a
    have t2 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 1^2) : ℝ) hg4
    have t3 := mul_eq_zero_of_right ((k 4*x 1 - k 5*x 1^2) : ℝ) hg4
    have c0_4 := mul_eq_zero_of_right ((k 4*x 1) : ℝ) hg4
    have c1_4 := mul_eq_zero_of_right ((k 4*x 1) : ℝ) hg4
    linarith [t0, t1, t2, t3, c0_4, c1_4]
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < 1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hgs4 : 0 < 1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp0 hgs0) hN0)
    have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t2 := (mul_pos (mul_pos hs0 hgs0) hU0)
    have t3 := (mul_pos (mul_pos hzp0 hgs0) hN1)
    have t4 := (mul_pos (mul_pos hs0 hgs2) hN1)
    have t5 := (mul_pos (mul_pos hzp0 hs1) hU1)
    have t6 := (mul_pos (mul_pos hzp0 hgs2) hU1)
    have t7 := (mul_pos (mul_pos hzp0 hgs4) hU1)
    have t8 := (mul_pos (mul_pos hs0 hzp1) hU1)
    have t9 := (mul_pos (mul_pos hs0 hgs0) hU1)
    have t10 := (mul_pos (mul_pos hs1 hgs0) hU1)
    have t11 := (mul_pos (mul_pos hs1 hgs4) hU1)
    have t12 := (mul_pos (mul_pos hgs0 hgs0) hU1)
    have t13 := (mul_pos (mul_pos hgs0 hgs4) hU1)
    have t14 := (mul_pos (mul_pos hgs2 hgs2) hU1)
    have t15 := (mul_pos (mul_pos hgs4 hgs4) hU1)
    have t16 := (mul_pos (mul_pos hzp0 hgs0) hP0a)
    have t17 := (mul_pos (mul_pos hs0 hgs0) hP0a)
    have t18 := (mul_pos (mul_pos hzp0 hgs2) hP2a)
    have t19 := (mul_pos (mul_pos hs1 hgs2) hP2a)
    have t20 := (mul_pos (mul_pos hgs0 hgs0) hP2a)
    have t21 := (mul_pos (mul_pos hgs0 hgs4) hP2a)
    have t22 := (mul_pos (mul_pos hs0 hzp1) hP2b)
    have t23 := (mul_pos (mul_pos hs0 hgs4) hP2b)
    have t24 := (mul_pos (mul_pos hzp1 hgs2) hP2b)
    have t25 := (mul_pos (mul_pos hs1 hgs0) hP2b)
    have t26 := (mul_pos (mul_pos hgs2 hgs4) hP2b)
    have t27 := (mul_pos (mul_pos hs0 hzp1) hP4a)
    have t28 := (mul_pos (mul_pos hzp0 hgs0) hP4b)
    have t29 := (mul_pos (mul_pos hzp0 hgs4) hP4b)
    have t30 := (mul_pos (mul_pos hs0 hgs2) hP4b)
    have t31 := (mul_pos (mul_pos hzp1 hgs0) hP4b)
    have t32 := (mul_pos (mul_pos hzp1 hgs4) hP4b)
    have t33 := (mul_pos (mul_pos hs1 hgs2) hP4b)
    have t34 := (mul_pos (mul_pos hgs0 hgs0) hP4b)
    have t35 := (mul_pos (mul_pos hgs0 hgs4) hP4b)
    have t36 := (mul_pos (mul_pos hgs2 hgs4) hP4b)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36]
  · have hgs2 : 0 < -1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hgs4 : 0 < -1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := hU0
    have t1 := hP2b
    have t2 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg0
    have t3 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 1^2) : ℝ) hg0
    have c0_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    have c1_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    linarith [t0, t1, t2, t3, c0_0, c1_0]
  · have hgs2 : 0 < -1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := hU0
    have t1 := hP2b
    have t2 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg0
    have t3 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 1^2) : ℝ) hg0
    have c0_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    have c0_4 := mul_eq_zero_of_right ((k 4*x 1) : ℝ) hg4
    have c1_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    have c1_4 := mul_eq_zero_of_right ((k 4*x 1) : ℝ) hg4
    linarith [t0, t1, t2, t3, c0_0, c0_4, c1_0, c1_4]
  · have hgs2 : 0 < -1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hgs4 : 0 < 1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := hU0
    have t1 := hP2b
    have t2 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg0
    have t3 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 1^2) : ℝ) hg0
    have c0_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    have c1_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    linarith [t0, t1, t2, t3, c0_0, c1_0]
  · have hgs4 : 0 < -1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := hU0
    have t1 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg0
    have t2 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 1^2) : ℝ) hg0
    have t3 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 1^2) : ℝ) hg2
    have c0_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    have c0_2 := mul_eq_zero_of_right ((k 2*x 0^2) : ℝ) hg2
    linarith [t0, t1, t2, t3, c0_0, c0_2]
  · have t0 := hU0
    have t1 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg0
    have t2 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 1^2) : ℝ) hg0
    have t3 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 1^2) : ℝ) hg2
    have c0_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    have c0_2 := mul_eq_zero_of_right ((k 2*x 0^2) : ℝ) hg2
    have c0_4 := mul_eq_zero_of_right ((k 4*x 1) : ℝ) hg4
    linarith [t0, t1, t2, t3, c0_0, c0_2, c0_4]
  · have hgs4 : 0 < 1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := hU0
    have t1 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg0
    have t2 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 1^2) : ℝ) hg0
    have t3 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 1^2) : ℝ) hg2
    have c0_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    have c0_2 := mul_eq_zero_of_right ((k 2*x 0^2) : ℝ) hg2
    linarith [t0, t1, t2, t3, c0_0, c0_2]
  · have hgs2 : 0 < 1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hgs4 : 0 < -1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hs0 hzp1) hN1)
    have t1 := (mul_pos (mul_pos hs0 hgs4) hN1)
    have t2 := (mul_pos (mul_pos hzp1 hgs2) hN1)
    have t3 := (mul_pos (mul_pos hzp1 hgs4) hN1)
    have t4 := (mul_pos (mul_pos hgs2 hgs4) hN1)
    have t5 := (mul_pos (mul_pos hzp1 hgs4) hU1)
    have t6 := (mul_pos (mul_pos hgs4 hgs4) hU1)
    have t7 := (mul_pos (mul_pos hzp1 hgs4) hP2a)
    have t8 := (mul_pos (mul_pos hzp1 hs1) hP4a)
    have t9 := (mul_pos (mul_pos hs1 hgs4) hP4a)
    have t10 := mul_eq_zero_of_right ((k 2*x 0^2*z1^2 - k 3*x 1^2*z1^2) : ℝ) hg0
    have t11 := mul_eq_zero_of_right ((k 4*x 1*z1^2 - k 5*x 1^2*z1^2) : ℝ) hg0
    have t12 := mul_eq_zero_of_right ((k 2*x 0^2*z0^2*z1^2 - k 3*x 1^2*z1^4) : ℝ) hg0
    have t13 := mul_eq_zero_of_right ((k 4*x 1*z1^3 - k 5*x 1^2*z1^4) : ℝ) hg0
    have c0_0 := mul_eq_zero_of_right ((-k 0*x 0*z0*z1 + k 0*x 0*z1) : ℝ) hg0
    have c1_0 := mul_eq_zero_of_right ((-k 0*x 0*z0*z1^2 + k 0*x 0*z0*z1 + k 0*x 0*z1^2 - k 0*x 0*z1) : ℝ) hg0
    have c2_0 := mul_eq_zero_of_right ((k 0*x 0*z0^2*z1 - k 0*x 0*z1^3) : ℝ) hg0
    have c3_0 := mul_eq_zero_of_right ((k 0*x 0*z1^3 - k 0*x 0*z1^2) : ℝ) hg0
    have c4_0 := mul_eq_zero_of_right ((k 0*x 0*z0^2*z1^2 - k 0*x 0*z0^2*z1 - k 0*x 0*z1^4 + k 0*x 0*z1^3) : ℝ) hg0
    have c5_0 := mul_eq_zero_of_right ((k 0*x 0*z1^3 - k 0*x 0*z1^2) : ℝ) hg0
    have c6_0 := mul_eq_zero_of_right ((k 0*x 0*z1^4 - 2*k 0*x 0*z1^3 + k 0*x 0*z1^2) : ℝ) hg0
    have c7_0 := mul_eq_zero_of_right ((k 0*x 0*z1^3 - k 0*x 0*z1^2) : ℝ) hg0
    have c8_0 := mul_eq_zero_of_right ((-k 0*x 0*z1^2 + k 0*x 0*z1) : ℝ) hg0
    have c9_0 := mul_eq_zero_of_right ((-k 0*x 0*z1^3 + 2*k 0*x 0*z1^2 - k 0*x 0*z1) : ℝ) hg0
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, c0_0, c1_0, c2_0, c3_0, c4_0, c5_0, c6_0, c7_0, c8_0, c9_0]
  · have hgs2 : 0 < 1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := hU1
    have t1 := hP2a
    have t2 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 1^2) : ℝ) hg4
    have t3 := mul_eq_zero_of_right ((k 4*x 1 - k 5*x 1^2) : ℝ) hg4
    have c0_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    have c0_4 := mul_eq_zero_of_right ((k 4*x 1) : ℝ) hg4
    have c1_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    have c1_4 := mul_eq_zero_of_right ((k 4*x 1) : ℝ) hg4
    linarith [t0, t1, t2, t3, c0_0, c0_4, c1_0, c1_4]
  · have hgs2 : 0 < 1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hgs4 : 0 < 1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hs0 hgs2) hN1)
    have t1 := (mul_pos (mul_pos hzp0 hs1) hU1)
    have t2 := (mul_pos (mul_pos hzp0 hgs4) hU1)
    have t3 := (mul_pos (mul_pos hzp1 hzp1) hU1)
    have t4 := (mul_pos (mul_pos hzp1 hgs2) hU1)
    have t5 := (mul_pos (mul_pos hs1 hgs4) hU1)
    have t6 := (mul_pos hgs2 hP2a)
    have t7 := (mul_pos (mul_pos hzp0 hs1) hP2a)
    have t8 := (mul_pos (mul_pos hzp0 hgs2) hP2a)
    have t9 := (mul_pos (mul_pos hs0 hgs4) hP2a)
    have t10 := (mul_pos (mul_pos hzp1 hzp1) hP2a)
    have t11 := (mul_pos (mul_pos hzp0 hzp1) hP2b)
    have t12 := (mul_pos (mul_pos hzp0 hgs4) hP2b)
    have t13 := (mul_pos (mul_pos hs0 hzp1) hP4a)
    have t14 := (mul_pos (mul_pos hzp0 hgs4) hP4b)
    have t15 := (mul_pos (mul_pos hs0 hgs2) hP4b)
    have t16 := (mul_pos (mul_pos hzp1 hzp1) hP4b)
    have t17 := (mul_pos (mul_pos hzp1 hgs2) hP4b)
    have t18 := (mul_pos (mul_pos hs1 hgs2) hP4b)
    have t19 := mul_eq_zero_of_right ((k 2*x 0^2*z0^2 - k 3*x 1^2*z1^2) : ℝ) hg0
    have t20 := mul_eq_zero_of_right ((k 4*x 1*z1 - k 5*x 1^2*z1^2) : ℝ) hg0
    have t21 := mul_eq_zero_of_right ((k 2*x 0^2*z0 - k 3*x 1^2*z0) : ℝ) hg0
    have t22 := mul_eq_zero_of_right ((k 4*x 1*z0 - k 5*x 1^2*z0) : ℝ) hg0
    have t23 := mul_eq_zero_of_right ((k 2*x 0^2*z0^3 - k 3*x 1^2*z0*z1^2) : ℝ) hg0
    have t24 := mul_eq_zero_of_right ((k 4*x 1*z0*z1 - k 5*x 1^2*z0*z1^2) : ℝ) hg0
    have t25 := mul_eq_zero_of_right ((k 2*x 0^2*z1 - k 3*x 1^2*z1) : ℝ) hg0
    have t26 := mul_eq_zero_of_right ((k 4*x 1*z1 - k 5*x 1^2*z1) : ℝ) hg0
    have t27 := mul_eq_zero_of_right ((k 2*x 0^2*z0^2*z1 - k 3*x 1^2*z1^3) : ℝ) hg0
    have t28 := mul_eq_zero_of_right ((k 4*x 1*z1^2 - k 5*x 1^2*z1^3) : ℝ) hg0
    have t29 := mul_eq_zero_of_right ((k 2*x 0^2*z0*z1 - k 3*x 1^2*z0*z1) : ℝ) hg0
    have t30 := mul_eq_zero_of_right ((k 4*x 1*z0*z1 - k 5*x 1^2*z0*z1) : ℝ) hg0
    have t31 := mul_eq_zero_of_right ((k 2*x 0^2*z1^2 - k 3*x 1^2*z1^2) : ℝ) hg0
    have t32 := mul_eq_zero_of_right ((k 4*x 1*z1^2 - k 5*x 1^2*z1^2) : ℝ) hg0
    have c0_0 := mul_eq_zero_of_right ((-k 0*x 0*z0^3 + k 0*x 0*z0^2 + k 0*x 0*z0*z1^2 - k 0*x 0*z1^2) : ℝ) hg0
    have c1_0 := mul_eq_zero_of_right ((-k 0*x 0*z0*z1 + k 0*x 0*z0) : ℝ) hg0
    have c2_0 := mul_eq_zero_of_right ((-k 0*x 0*z0*z1^2 + k 0*x 0*z0*z1) : ℝ) hg0
    have c3_0 := mul_eq_zero_of_right ((k 0*x 0*z1^2) : ℝ) hg0
    have c4_0 := mul_eq_zero_of_right ((k 0*x 0*z0^2*z1 - k 0*x 0*z1^3) : ℝ) hg0
    have c5_0 := mul_eq_zero_of_right ((k 0*x 0*z1^3 - 2*k 0*x 0*z1^2 + k 0*x 0*z1) : ℝ) hg0
    have c6_0 := mul_eq_zero_of_right ((k 0*x 0*z0^2 - k 0*x 0*z1^2) : ℝ) hg0
    have c7_0 := mul_eq_zero_of_right ((-k 0*x 0*z0*z1 + k 0*x 0*z0) : ℝ) hg0
    have c8_0 := mul_eq_zero_of_right ((k 0*x 0*z0^3 - k 0*x 0*z0*z1^2) : ℝ) hg0
    have c9_0 := mul_eq_zero_of_right ((k 0*x 0*z0*z1^2 - k 0*x 0*z0*z1 - k 0*x 0*z1^2 + k 0*x 0*z1) : ℝ) hg0
    have c10_0 := mul_eq_zero_of_right ((k 0*x 0*z1^2) : ℝ) hg0
    have c11_0 := mul_eq_zero_of_right ((k 0*x 0*z0*z1) : ℝ) hg0
    have c12_0 := mul_eq_zero_of_right ((-k 0*x 0*z0*z1^2 + k 0*x 0*z0*z1) : ℝ) hg0
    have c13_0 := mul_eq_zero_of_right ((-k 0*x 0*z0*z1 + k 0*x 0*z1) : ℝ) hg0
    have c14_0 := mul_eq_zero_of_right ((-k 0*x 0*z0*z1^2 + k 0*x 0*z0*z1) : ℝ) hg0
    have c15_0 := mul_eq_zero_of_right ((-k 0*x 0*z0^3 + k 0*x 0*z0^2 + k 0*x 0*z0*z1^2 - k 0*x 0*z1^2) : ℝ) hg0
    have c16_0 := mul_eq_zero_of_right ((k 0*x 0*z1^2) : ℝ) hg0
    have c17_0 := mul_eq_zero_of_right ((k 0*x 0*z0^2*z1 - k 0*x 0*z1^3) : ℝ) hg0
    have c18_0 := mul_eq_zero_of_right ((-k 0*x 0*z0^2*z1 + k 0*x 0*z0^2 + k 0*x 0*z1^3 - k 0*x 0*z1^2) : ℝ) hg0
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, c0_0, c1_0, c2_0, c3_0, c4_0, c5_0, c6_0, c7_0, c8_0, c9_0, c10_0, c11_0, c12_0, c13_0, c14_0, c15_0, c16_0, c17_0, c18_0]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < -1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hgs4 : 0 < -1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hs0 hgs4) hN0)
    have t1 := (mul_pos (mul_pos hzp1 hs1) hN0)
    have t2 := (mul_pos (mul_pos hs1 hgs4) hU0)
    have t3 := (mul_pos (mul_pos hzp1 hs1) hN1)
    have t4 := (mul_pos (mul_pos hs1 hgs4) hN1)
    have t5 := (mul_pos (mul_pos hs0 hgs4) hU1)
    have t6 := (mul_pos (mul_pos hzp0 hgs4) hP0a)
    have t7 := (mul_pos (mul_pos hs0 hgs4) hP0a)
    have t8 := (mul_pos (mul_pos hs0 hgs4) hP0b)
    have t9 := (mul_pos (mul_pos hzp1 hs1) hP0b)
    have t10 := (mul_pos (mul_pos hs1 hgs4) hP0b)
    have t11 := (mul_pos (mul_pos hzp1 hs1) hP4a)
    have t12 := (mul_pos (mul_pos hzp0 hgs4) hP4b)
    have t13 := (mul_pos (mul_pos hzp1 hgs4) hP4b)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < -1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := (mul_pos (mul_pos hs1 hgs2) hN0)
    have t1 := (mul_pos hzp1 hU0)
    have t2 := (mul_pos (mul_pos hzp0 hzp0) hU0)
    have t3 := (mul_pos (mul_pos hzp1 hgs0) hU0)
    have t4 := (mul_pos (mul_pos hs1 hgs0) hU0)
    have t5 := (mul_pos (mul_pos hzp0 hzp1) hN1)
    have t6 := (mul_pos hgs0 hU1)
    have t7 := (mul_pos (mul_pos hzp0 hs1) hP0a)
    have t8 := (mul_pos (mul_pos hzp0 hzp0) hP0b)
    have t9 := (mul_pos (mul_pos hzp1 hgs0) hP0b)
    have t10 := (mul_pos (mul_pos hzp1 hgs2) hP0b)
    have t11 := (mul_pos (mul_pos hs1 hgs2) hP0b)
    have t12 := (mul_pos hzp1 hP2b)
    have t13 := (mul_pos (mul_pos hs0 hzp1) hP2b)
    have t14 := mul_eq_zero_of_right ((k 0*x 0*z0 - k 1*x 0^2*z0^2) : ℝ) hg4
    have t15 := mul_eq_zero_of_right ((k 0*x 0*z0 - k 1*x 0^2*z0) : ℝ) hg4
    have t16 := mul_eq_zero_of_right ((k 4*x 1*z0 - k 5*x 1^2*z0) : ℝ) hg4
    have t17 := mul_eq_zero_of_right ((k 0*x 0*z1 - k 1*x 0^2*z1) : ℝ) hg4
    have t18 := mul_eq_zero_of_right ((k 2*x 0^2*z1 - k 3*x 1^2*z1) : ℝ) hg4
    have t19 := mul_eq_zero_of_right ((k 0*x 0*z0*z1 - k 1*x 0^2*z0^2*z1) : ℝ) hg4
    have t20 := mul_eq_zero_of_right ((k 2*x 0^2*z0^2*z1 - k 3*x 1^2*z1^3) : ℝ) hg4
    have t21 := mul_eq_zero_of_right ((k 4*x 1*z0^2 - k 5*x 1^2*z0^2) : ℝ) hg4
    have t22 := mul_eq_zero_of_right ((k 0*x 0*z0*z1 - k 1*x 0^2*z0*z1) : ℝ) hg4
    have t23 := mul_eq_zero_of_right ((k 4*x 1*z0*z1 - k 5*x 1^2*z0*z1) : ℝ) hg4
    have c0_4 := mul_eq_zero_of_right ((k 4*x 1*z0^2*z1 - k 4*x 1*z0^2 - k 4*x 1*z1^3 + k 4*x 1*z1^2) : ℝ) hg4
    have c1_4 := mul_eq_zero_of_right ((k 4*x 1*z1) : ℝ) hg4
    have c2_4 := mul_eq_zero_of_right ((k 4*x 1*z0^2) : ℝ) hg4
    have c3_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^2*z1 + k 4*x 1*z0*z1) : ℝ) hg4
    have c4_4 := mul_eq_zero_of_right ((k 4*x 1*z0^2*z1 - k 4*x 1*z0^2 - k 4*x 1*z0*z1 + k 4*x 1*z0) : ℝ) hg4
    have c5_4 := mul_eq_zero_of_right ((k 4*x 1*z0*z1) : ℝ) hg4
    have c6_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^2 + k 4*x 1*z0) : ℝ) hg4
    have c7_4 := mul_eq_zero_of_right ((-k 4*x 1*z0*z1 + k 4*x 1*z0) : ℝ) hg4
    have c8_4 := mul_eq_zero_of_right ((k 4*x 1*z0^2) : ℝ) hg4
    have c9_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^2*z1 + k 4*x 1*z0*z1) : ℝ) hg4
    have c10_4 := mul_eq_zero_of_right ((-k 4*x 1*z0^2*z1 + k 4*x 1*z1^3) : ℝ) hg4
    have c11_4 := mul_eq_zero_of_right ((k 4*x 1*z0^2*z1 - k 4*x 1*z0^2 - k 4*x 1*z1^3 + k 4*x 1*z1^2) : ℝ) hg4
    have c12_4 := mul_eq_zero_of_right ((k 4*x 1*z1) : ℝ) hg4
    have c13_4 := mul_eq_zero_of_right ((-k 4*x 1*z0*z1 + k 4*x 1*z1) : ℝ) hg4
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, c0_4, c1_4, c2_4, c3_4, c4_4, c5_4, c6_4, c7_4, c8_4, c9_4, c10_4, c11_4, c12_4, c13_4]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < -1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hgs4 : 0 < 1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp0 hgs0) hU0)
    have t1 := (mul_pos (mul_pos hzp0 hgs2) hU0)
    have t2 := (mul_pos (mul_pos hs0 hgs2) hU0)
    have t3 := (mul_pos (mul_pos hzp1 hgs0) hU0)
    have t4 := (mul_pos (mul_pos hgs2 hgs2) hU0)
    have t5 := (mul_pos (mul_pos hgs2 hgs4) hU0)
    have t6 := (mul_pos (mul_pos hzp0 hgs0) hU1)
    have t7 := (mul_pos (mul_pos hzp1 hgs0) hU1)
    have t8 := (mul_pos (mul_pos hgs0 hgs2) hU1)
    have t9 := (mul_pos (mul_pos hzp0 hgs2) hP0b)
    have t10 := (mul_pos (mul_pos hzp0 hgs4) hP0b)
    have t11 := (mul_pos (mul_pos hzp1 hgs2) hP0b)
    have t12 := (mul_pos (mul_pos hzp1 hgs4) hP0b)
    have t13 := (mul_pos (mul_pos hgs2 hgs2) hP0b)
    have t14 := (mul_pos (mul_pos hgs2 hgs4) hP0b)
    have t15 := (mul_pos (mul_pos hs0 hgs2) hP2b)
    have t16 := (mul_pos (mul_pos hzp1 hgs2) hP2b)
    have t17 := (mul_pos (mul_pos hzp0 hgs0) hP4b)
    have t18 := (mul_pos (mul_pos hzp1 hgs0) hP4b)
    have t19 := (mul_pos (mul_pos hgs0 hgs2) hP4b)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs4 : 0 < -1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp0 hgs0) hN0)
    have t1 := (mul_pos (mul_pos hzp0 hgs4) hN0)
    have t2 := (mul_pos (mul_pos hzp1 hgs0) hN0)
    have t3 := (mul_pos (mul_pos hzp1 hgs4) hN0)
    have t4 := (mul_pos (mul_pos hgs0 hgs0) hN0)
    have t5 := (mul_pos (mul_pos hgs4 hgs4) hN0)
    have t6 := (mul_pos (mul_pos hs0 hgs4) hU0)
    have t7 := (mul_pos (mul_pos hgs0 hgs4) hU0)
    have t8 := (mul_pos (mul_pos hs0 hgs4) hN1)
    have t9 := (mul_pos (mul_pos hzp1 hs1) hN1)
    have t10 := (mul_pos (mul_pos hzp1 hgs4) hN1)
    have t11 := (mul_pos (mul_pos hgs0 hgs0) hN1)
    have t12 := (mul_pos (mul_pos hgs0 hgs4) hN1)
    have t13 := (mul_pos (mul_pos hgs4 hgs4) hN1)
    have t14 := (mul_pos (mul_pos hzp0 hgs4) hU1)
    have t15 := (mul_pos (mul_pos hzp1 hs1) hU1)
    have t16 := (mul_pos (mul_pos hzp1 hgs0) hU1)
    have t17 := (mul_pos (mul_pos hs0 hgs4) hP0a)
    have t18 := (mul_pos (mul_pos hzp0 hgs4) hP4a)
    have t19 := (mul_pos (mul_pos hs0 hzp1) hP4a)
    have t20 := (mul_pos (mul_pos hs0 hgs4) hP4a)
    have t21 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg2
    have t22 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 1^2) : ℝ) hg2
    have t23 := mul_eq_zero_of_right ((k 4*x 1 - k 5*x 1^2) : ℝ) hg2
    have t24 := mul_eq_zero_of_right ((k 0*x 0*z0 - k 1*x 0^2*z0^2) : ℝ) hg2
    have t25 := mul_eq_zero_of_right ((k 4*x 1*z1 - k 5*x 1^2*z1^2) : ℝ) hg2
    have t26 := mul_eq_zero_of_right ((k 0*x 0*z0 - k 1*x 0^2*z0) : ℝ) hg2
    have t27 := mul_eq_zero_of_right ((k 2*x 0^2*z0 - k 3*x 1^2*z0) : ℝ) hg2
    have t28 := mul_eq_zero_of_right ((k 4*x 1*z0 - k 5*x 1^2*z0) : ℝ) hg2
    have t29 := mul_eq_zero_of_right ((k 0*x 0*z0^2 - k 1*x 0^2*z0^3) : ℝ) hg2
    have t30 := mul_eq_zero_of_right ((k 4*x 1*z0*z1 - k 5*x 1^2*z0*z1^2) : ℝ) hg2
    have t31 := mul_eq_zero_of_right ((k 0*x 0*z1 - k 1*x 0^2*z1) : ℝ) hg2
    have t32 := mul_eq_zero_of_right ((k 2*x 0^2*z1 - k 3*x 1^2*z1) : ℝ) hg2
    have t33 := mul_eq_zero_of_right ((k 4*x 1*z1 - k 5*x 1^2*z1) : ℝ) hg2
    have t34 := mul_eq_zero_of_right ((k 0*x 0*z0*z1 - k 1*x 0^2*z0^2*z1) : ℝ) hg2
    have t35 := mul_eq_zero_of_right ((k 4*x 1*z1^2 - k 5*x 1^2*z1^3) : ℝ) hg2
    have t36 := mul_eq_zero_of_right ((k 0*x 0*z0^2 - k 1*x 0^2*z0^2) : ℝ) hg2
    have t37 := mul_eq_zero_of_right ((k 4*x 1*z0^2 - k 5*x 1^2*z0^2) : ℝ) hg2
    have t38 := mul_eq_zero_of_right ((k 0*x 0*z0^3 - k 1*x 0^2*z0^4) : ℝ) hg2
    have t39 := mul_eq_zero_of_right ((k 4*x 1*z0^2*z1 - k 5*x 1^2*z0^2*z1^2) : ℝ) hg2
    have t40 := mul_eq_zero_of_right ((k 2*x 0^2*z0*z1 - k 3*x 1^2*z0*z1) : ℝ) hg2
    have t41 := mul_eq_zero_of_right ((k 0*x 0*z1^2 - k 1*x 0^2*z1^2) : ℝ) hg2
    have t42 := mul_eq_zero_of_right ((k 2*x 0^2*z1^2 - k 3*x 1^2*z1^2) : ℝ) hg2
    have t43 := mul_eq_zero_of_right ((k 4*x 1*z1^2 - k 5*x 1^2*z1^2) : ℝ) hg2
    have t44 := mul_eq_zero_of_right ((k 0*x 0*z0*z1^2 - k 1*x 0^2*z0^2*z1^2) : ℝ) hg2
    have t45 := mul_eq_zero_of_right ((k 4*x 1*z1^3 - k 5*x 1^2*z1^4) : ℝ) hg2
    have c0_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^3 + k 2*x 0^2*z0^2) : ℝ) hg2
    have c1_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0*z1^2 - k 2*x 0^2*z0*z1) : ℝ) hg2
    have c2_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2*z1 + k 2*x 0^2*z0*z1) : ℝ) hg2
    have c3_2 := mul_eq_zero_of_right ((k 2*x 0^2*z1^3 - k 2*x 0^2*z1^2) : ℝ) hg2
    have c4_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0^4 - 2*k 2*x 0^2*z0^3 + k 2*x 0^2*z0^2) : ℝ) hg2
    have c5_2 := mul_eq_zero_of_right ((k 2*x 0^2*z1^4 - 2*k 2*x 0^2*z1^3 + k 2*x 0^2*z1^2) : ℝ) hg2
    have c6_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0*z1^2 + k 2*x 0^2*z0*z1 + k 2*x 0^2*z1^2 - k 2*x 0^2*z1) : ℝ) hg2
    have c7_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2*z1^2 + k 2*x 0^2*z0^2*z1 + k 2*x 0^2*z0*z1^2 - k 2*x 0^2*z0*z1) : ℝ) hg2
    have c8_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0*z1^2 + k 2*x 0^2*z0*z1 + k 2*x 0^2*z1^2 - k 2*x 0^2*z1) : ℝ) hg2
    have c9_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z1^2 + k 2*x 0^2*z1) : ℝ) hg2
    have c10_2 := mul_eq_zero_of_right ((k 2*x 0^2*z1^3 - k 2*x 0^2*z1^2) : ℝ) hg2
    have c11_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0^4 - 2*k 2*x 0^2*z0^3 + k 2*x 0^2*z0^2) : ℝ) hg2
    have c12_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2*z1^2 + k 2*x 0^2*z0^2*z1 + k 2*x 0^2*z0*z1^2 - k 2*x 0^2*z0*z1) : ℝ) hg2
    have c13_2 := mul_eq_zero_of_right ((k 2*x 0^2*z1^4 - 2*k 2*x 0^2*z1^3 + k 2*x 0^2*z1^2) : ℝ) hg2
    have c14_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0*z1^2 - k 2*x 0^2*z0*z1) : ℝ) hg2
    have c15_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z1^2 + k 2*x 0^2*z1) : ℝ) hg2
    have c16_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2*z1 + k 2*x 0^2*z0*z1) : ℝ) hg2
    have c17_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0*z1^2 + k 2*x 0^2*z0*z1 + k 2*x 0^2*z1^2 - k 2*x 0^2*z1) : ℝ) hg2
    have c18_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0*z1^2 - k 2*x 0^2*z0*z1) : ℝ) hg2
    have c19_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0*z1 + k 2*x 0^2*z1) : ℝ) hg2
    have c20_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0*z1^2 + k 2*x 0^2*z0*z1 + k 2*x 0^2*z1^2 - k 2*x 0^2*z1) : ℝ) hg2
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, c0_2, c1_2, c2_2, c3_2, c4_2, c5_2, c6_2, c7_2, c8_2, c9_2, c10_2, c11_2, c12_2, c13_2, c14_2, c15_2, c16_2, c17_2, c18_2, c19_2, c20_2]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have t0 := hU1
    have t1 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 1^2) : ℝ) hg4
    have t2 := mul_eq_zero_of_right ((k 4*x 1 - k 5*x 1^2) : ℝ) hg4
    have c0_2 := mul_eq_zero_of_right ((k 2*x 0^2) : ℝ) hg2
    have c0_4 := mul_eq_zero_of_right ((k 4*x 1) : ℝ) hg4
    linarith [t0, t1, t2, c0_2, c0_4]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs4 : 0 < 1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos hzp1 hU0)
    have t1 := (mul_pos hgs0 hU0)
    have t2 := (mul_pos hgs4 hU0)
    have t3 := (mul_pos hzp0 hU1)
    have t4 := (mul_pos hgs0 hU1)
    have t5 := (mul_pos hgs4 hU1)
    have t6 := (mul_pos hzp1 hP0b)
    have t7 := (mul_pos hgs0 hP0b)
    have t8 := (mul_pos hgs4 hP0b)
    have t9 := (mul_pos hzp0 hP4b)
    have t10 := (mul_pos hgs0 hP4b)
    have t11 := (mul_pos hgs4 hP4b)
    have t12 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 1^2) : ℝ) hg2
    have t13 := mul_eq_zero_of_right ((k 2*x 0^2*z0 - k 3*x 1^2*z0) : ℝ) hg2
    have t14 := mul_eq_zero_of_right ((k 2*x 0^2*z1 - k 3*x 1^2*z1) : ℝ) hg2
    have c0_2 := mul_eq_zero_of_right ((k 2*x 0^2*z1) : ℝ) hg2
    have c1_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2 + k 2*x 0^2*z0) : ℝ) hg2
    have c2_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z1^2 + k 2*x 0^2*z1) : ℝ) hg2
    have c3_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0) : ℝ) hg2
    have c4_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2 + k 2*x 0^2*z0) : ℝ) hg2
    have c5_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z1^2 + k 2*x 0^2*z1) : ℝ) hg2
    have c6_2 := mul_eq_zero_of_right ((k 2*x 0^2*z1) : ℝ) hg2
    have c7_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2 + k 2*x 0^2*z0) : ℝ) hg2
    have c8_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z1^2 + k 2*x 0^2*z1) : ℝ) hg2
    have c9_2 := mul_eq_zero_of_right ((k 2*x 0^2*z0) : ℝ) hg2
    have c10_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z0^2 + k 2*x 0^2*z0) : ℝ) hg2
    have c11_2 := mul_eq_zero_of_right ((-k 2*x 0^2*z1^2 + k 2*x 0^2*z1) : ℝ) hg2
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, c0_2, c1_2, c2_2, c3_2, c4_2, c5_2, c6_2, c7_2, c8_2, c9_2, c10_2, c11_2]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < 1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hgs4 : 0 < -1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hs0 hzp1) hP0a)
    have t1 := (mul_pos (mul_pos hs0 hgs4) hP0a)
    have t2 := (mul_pos (mul_pos hzp1 hgs0) hP0a)
    have t3 := (mul_pos (mul_pos hzp1 hgs2) hP0a)
    have t4 := (mul_pos (mul_pos hzp1 hgs4) hP0a)
    have t5 := (mul_pos (mul_pos hgs0 hgs4) hP0a)
    have t6 := (mul_pos (mul_pos hgs2 hgs4) hP0a)
    have t7 := (mul_pos (mul_pos hgs4 hgs4) hP0a)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < 1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have t0 := hU1
    have t1 := hP2a
    have t2 := mul_eq_zero_of_right ((k 2*x 0^2 - k 3*x 1^2) : ℝ) hg4
    have t3 := mul_eq_zero_of_right ((k 4*x 1 - k 5*x 1^2) : ℝ) hg4
    have c0_4 := mul_eq_zero_of_right ((k 4*x 1) : ℝ) hg4
    have c1_4 := mul_eq_zero_of_right ((k 4*x 1) : ℝ) hg4
    linarith [t0, t1, t2, t3, c0_4, c1_4]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hgs2 : 0 < 1 * ((z0^2 - z1^2) : ℝ) := by linarith
    have hgs4 : 0 < 1 * ((-z1^2 + z1) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hP2a := mul_pos hkp2 hgs2
    have hP2b := mul_pos hkp3 hgs2
    have hP4a := mul_pos hkp4 hgs4
    have hP4b := mul_pos hkp5 hgs4
    have t0 := (mul_pos (mul_pos hzp0 hgs4) hU0)
    have t1 := (mul_pos (mul_pos hzp1 hgs4) hU0)
    have t2 := (mul_pos (mul_pos hgs2 hgs4) hU0)
    have t3 := (mul_pos (mul_pos hzp0 hgs2) hU1)
    have t4 := (mul_pos (mul_pos hzp0 hgs4) hU1)
    have t5 := (mul_pos (mul_pos hs0 hgs2) hU1)
    have t6 := (mul_pos (mul_pos hzp1 hgs4) hU1)
    have t7 := (mul_pos (mul_pos hgs0 hgs2) hU1)
    have t8 := (mul_pos (mul_pos hgs2 hgs2) hU1)
    have t9 := (mul_pos (mul_pos hzp0 hgs4) hP0b)
    have t10 := (mul_pos (mul_pos hzp1 hgs4) hP0b)
    have t11 := (mul_pos (mul_pos hgs2 hgs4) hP0b)
    have t12 := (mul_pos (mul_pos hzp0 hgs2) hP2a)
    have t13 := (mul_pos (mul_pos hs1 hgs2) hP2a)
    have t14 := (mul_pos (mul_pos hzp0 hgs2) hP4b)
    have t15 := (mul_pos (mul_pos hzp0 hgs4) hP4b)
    have t16 := (mul_pos (mul_pos hs0 hgs2) hP4b)
    have t17 := (mul_pos (mul_pos hzp1 hgs4) hP4b)
    have t18 := (mul_pos (mul_pos hgs0 hgs2) hP4b)
    have t19 := (mul_pos (mul_pos hgs2 hgs2) hP4b)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19]

set_option maxHeartbeats 20000000 in
theorem case_128_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp2)
  have t5 := (mul_pos hs0 hkp3)
  linarith [t0, t1, t2, t3, t4, t5]

set_option maxHeartbeats 20000000 in
theorem case_128_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp2)
  have t5 := (mul_pos hs1 hkp3)
  have t6 := (mul_pos (mul_pos hzp0 hs0) hkp3)
  have t7 := (mul_pos (mul_pos hs0 hs0) hkp3)
  have t8 := (mul_pos (mul_pos hzp1 hs1) hkp3)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8]

set_option maxHeartbeats 20000000 in
theorem case_128_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 2], ![0, 1]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 3 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 3 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 0 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 0 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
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

theorem atmostone_128 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 2], ![0, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![0, 2], ![0, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 2], ![0, 1]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_128_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_128_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_128_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_128_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_128_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_128_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_128_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_128_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_129_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1^2*z1^2 - 2*k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1^2*z0 + 2*k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1^2*z1^2 - 2*k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1^2*z0 + 2*k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + 2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + 2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2*z1 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + 2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + 2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2*z1 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((-z0 + z1) : ℝ) 0 with hh0 | hh0 | hh0
  · have hhs0 : 0 < -1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos (mul_pos hs0 hzp1) hU0)
    have t1 := (mul_pos (mul_pos hs1 hs1) hU0)
    have t2 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hU0)
    have t3 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hU0)
    have t4 := (mul_pos (mul_pos (mul_pos hs0 hs0) hhs0) hU0)
    have t5 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hhs0) hU0)
    have t6 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hU0)
    have t7 := (mul_pos (mul_pos (mul_pos hzp1 hhs0) hhs0) hU0)
    have t8 := (mul_pos (mul_pos (mul_pos hhs0 hhs0) hhs0) hU0)
    have t9 := (mul_pos hhs0 hN1)
    have t10 := (mul_pos (mul_pos hs0 hs0) hU1)
    have t11 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hU1)
    have t12 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hU1)
    have t13 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hhs0) hkp1)
    have t14 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hkp1)
    have t15 := (mul_pos (mul_pos (mul_pos hs0 hs0) hhs0) hkp1)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15]
  · have t0 := (mul_pos hzp0 hU0)
    have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
    have t3 := (mul_pos (mul_pos hzp1 hs1) hN1)
    have t4 := (mul_pos hzp0 hU1)
    have t5 := (mul_pos (mul_pos hs1 hs1) hU1)
    have t6 := (mul_pos (mul_pos hzp0 hs0) hkp1)
    have t7 := mul_eq_zero_of_right ((k 2*x 0^2) : ℝ) hh0
    have t8 := mul_eq_zero_of_right ((k 3*x 0*x 1) : ℝ) hh0
    have t9 := mul_eq_zero_of_right ((k 4*x 0^2) : ℝ) hh0
    have t10 := mul_eq_zero_of_right ((k 5*x 1^2) : ℝ) hh0
    have t11 := mul_eq_zero_of_right ((k 2*x 0^2*z0) : ℝ) hh0
    have t12 := mul_eq_zero_of_right ((k 4*x 0^2*z0) : ℝ) hh0
    have t13 := mul_eq_zero_of_right ((k 2*x 0^2*z1) : ℝ) hh0
    have t14 := mul_eq_zero_of_right ((k 3*x 0*x 1*z1) : ℝ) hh0
    have t15 := mul_eq_zero_of_right ((k 4*x 0^2*z1) : ℝ) hh0
    have t16 := mul_eq_zero_of_right ((k 5*x 1^2*z1) : ℝ) hh0
    have t17 := mul_eq_zero_of_right ((k 2*x 0^2*z0^2) : ℝ) hh0
    have t18 := mul_eq_zero_of_right ((k 4*x 0^2*z0^2) : ℝ) hh0
    have t19 := mul_eq_zero_of_right ((k 2*x 0^2*z0*z1) : ℝ) hh0
    have t20 := mul_eq_zero_of_right ((k 3*x 0*x 1*z0*z1) : ℝ) hh0
    have t21 := mul_eq_zero_of_right ((k 4*x 0^2*z0*z1) : ℝ) hh0
    have t22 := mul_eq_zero_of_right ((k 2*x 0^2*z1^2) : ℝ) hh0
    have t23 := mul_eq_zero_of_right ((k 3*x 0*x 1*z1^2) : ℝ) hh0
    have t24 := mul_eq_zero_of_right ((k 4*x 0^2*z1^2) : ℝ) hh0
    have t25 := mul_eq_zero_of_right ((k 5*x 1^2*z1^2) : ℝ) hh0
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25]
  · have hhs0 : 0 < 1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos (mul_pos hs1 hs1) hU0)
    have t1 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp0) hU0)
    have t2 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hU0)
    have t3 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hU0)
    have t4 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hzp1) hU0)
    have t5 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hU0)
    have t6 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hU0)
    have t7 := (mul_pos hzp0 hN1)
    have t8 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hkp1)
    have t9 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hkp1)
    have t10 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hkp1)
    have t11 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hhs0) hkp1)
    have t12 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hhs0) hkp2)
    have t13 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hhs0) hkp3)
    have t14 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hhs0) hkp3)
    have t15 := (mul_pos (mul_pos (mul_pos hzp0 hzp1) hhs0) hkp3)
    have t16 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hhs0) hkp4)
    have t17 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hhs0) hkp5)
    have t18 := (mul_pos (mul_pos (mul_pos hzp0 hzp1) hhs0) hkp5)
    have t19 := (mul_pos (mul_pos (mul_pos hs0 hhs0) hhs0) hkp5)
    have t20 := (mul_pos (mul_pos (mul_pos hhs0 hhs0) hhs0) hkp5)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20]

set_option maxHeartbeats 20000000 in
theorem case_129_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0 - k 3*x 0*x 1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1^2*z0 + 2*k 5*x 1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0 - k 3*x 0*x 1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1^2*z0 + 2*k 5*x 1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0 + k 3*x 0*x 1 + 2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp2)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp4)
  have t6 := (mul_pos hs0 hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6]

set_option maxHeartbeats 20000000 in
theorem case_129_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0^2) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1^2*z1^2 - 2*k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1^2*z0 + 2*k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2 + 2*k 5*x 1^2*z1^2 - 2*k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0 - 2*k 4*x 0^2*z0^2 + 2*k 4*x 0^2*z0 - 2*k 5*x 1^2*z0 + 2*k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + 2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + 2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2*z1 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + 2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + 2*k 4*x 0^2*z0^2 - 2*k 4*x 0^2*z1 - 2*k 5*x 1^2*z1^2 + 2*k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp2)
  have t5 := (mul_pos (mul_pos hzp0 hs1) hkp3)
  have t6 := (mul_pos (mul_pos hzp0 hs0) hkp4)
  have t7 := (mul_pos (mul_pos hzp0 hs1) hkp5)
  have t8 := (mul_pos (mul_pos hs0 hzp1) hkp5)
  have t9 := (mul_pos (mul_pos hzp1 hs1) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]

set_option maxHeartbeats 20000000 in
theorem case_129_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 0]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (2) * k 4 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (2) * k 4 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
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

theorem atmostone_129 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 0]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 0]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_129_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_129_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_129_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_129_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_129_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_129_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_129_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_129_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_130_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((-z0^2 + z0) : ℝ) 0 with hg0 | hg0 | hg0 <;> rcases lt_trichotomy ((-z0 + z1) : ℝ) 0 with hh0 | hh0 | hh0
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hhs0 : 0 < -1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos (mul_pos hzp0 hs0) hP0a)
    have t1 := (mul_pos (mul_pos hs0 hgs0) hP0a)
    have t2 := (mul_pos (mul_pos hzp1 hgs0) hP0a)
    have t3 := (mul_pos (mul_pos hgs0 hhs0) hP0a)
    linarith [t0, t1, t2, t3]
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have t0 := (mul_pos (mul_pos hzp0 hgs0) hN0)
    have t1 := (mul_pos (mul_pos hzp1 hs1) hN0)
    have t2 := (mul_pos (mul_pos hs1 hgs0) hN0)
    have t3 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t4 := (mul_pos (mul_pos hzp1 hgs0) hU0)
    have t5 := (mul_pos (mul_pos hzp0 hgs0) hU1)
    have t6 := (mul_pos (mul_pos hzp1 hs1) hU1)
    have t7 := (mul_pos (mul_pos hzp0 hs1) hP0a)
    have t8 := (mul_pos (mul_pos hzp0 hgs0) hP0a)
    have t9 := (mul_pos (mul_pos hs0 hgs0) hP0a)
    have t10 := (mul_pos (mul_pos hs0 hgs0) hP0b)
    have t11 := mul_eq_zero_of_right ((k 2*x 0^2) : ℝ) hh0
    have t12 := mul_eq_zero_of_right ((k 3*x 0*x 1) : ℝ) hh0
    have t13 := mul_eq_zero_of_right ((k 4*x 0*x 1) : ℝ) hh0
    have t14 := mul_eq_zero_of_right ((k 5*x 1^2) : ℝ) hh0
    have t15 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hh0
    have t16 := mul_eq_zero_of_right ((k 0*x 0*z0 - k 1*x 0^2*z0^2) : ℝ) hh0
    have t17 := mul_eq_zero_of_right ((k 2*x 0^2*z0) : ℝ) hh0
    have t18 := mul_eq_zero_of_right ((k 3*x 0*x 1*z0) : ℝ) hh0
    have t19 := mul_eq_zero_of_right ((k 4*x 0*x 1*z0) : ℝ) hh0
    have t20 := mul_eq_zero_of_right ((k 5*x 1^2*z0) : ℝ) hh0
    have t21 := mul_eq_zero_of_right ((k 0*x 0*z0^2 - k 1*x 0^2*z0^3) : ℝ) hh0
    have t22 := mul_eq_zero_of_right ((k 2*x 0^2*z1) : ℝ) hh0
    have t23 := mul_eq_zero_of_right ((k 3*x 0*x 1*z1) : ℝ) hh0
    have t24 := mul_eq_zero_of_right ((k 4*x 0*x 1*z1) : ℝ) hh0
    have t25 := mul_eq_zero_of_right ((k 5*x 1^2*z1) : ℝ) hh0
    have t26 := mul_eq_zero_of_right ((k 0*x 0*z1 - k 1*x 0^2*z1) : ℝ) hh0
    have t27 := mul_eq_zero_of_right ((k 0*x 0*z0*z1 - k 1*x 0^2*z0^2*z1) : ℝ) hh0
    have t28 := mul_eq_zero_of_right ((k 0*x 0*z0^2 - k 1*x 0^2*z0^2) : ℝ) hh0
    have t29 := mul_eq_zero_of_right ((k 2*x 0^2*z0*z1) : ℝ) hh0
    have t30 := mul_eq_zero_of_right ((k 3*x 0*x 1*z0*z1) : ℝ) hh0
    have t31 := mul_eq_zero_of_right ((k 4*x 0*x 1*z0*z1) : ℝ) hh0
    have t32 := mul_eq_zero_of_right ((k 5*x 1^2*z0*z1) : ℝ) hh0
    have t33 := mul_eq_zero_of_right ((k 2*x 0^2*z1^2) : ℝ) hh0
    have t34 := mul_eq_zero_of_right ((k 3*x 0*x 1*z1^2) : ℝ) hh0
    have t35 := mul_eq_zero_of_right ((k 4*x 0*x 1*z1^2) : ℝ) hh0
    have t36 := mul_eq_zero_of_right ((k 5*x 1^2*z1^2) : ℝ) hh0
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36]
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hhs0 : 0 < 1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos (mul_pos hzp0 hs0) hP0a)
    have t1 := (mul_pos (mul_pos hzp0 hgs0) hP0a)
    have t2 := (mul_pos (mul_pos hs1 hgs0) hP0a)
    have t3 := (mul_pos (mul_pos hgs0 hhs0) hP0a)
    linarith [t0, t1, t2, t3]
  · have hhs0 : 0 < -1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := hU0
    have t1 := (mul_pos hhs0 hU0)
    have t2 := (mul_pos hzp0 hN1)
    have t3 := (mul_pos hhs0 hN1)
    have t4 := (mul_pos hs0 hU1)
    have t5 := mul_eq_zero_of_right ((k 2*x 0^2) : ℝ) hg0
    have t6 := mul_eq_zero_of_right ((k 3*x 0*x 1) : ℝ) hg0
    have t7 := mul_eq_zero_of_right ((k 4*x 0*x 1) : ℝ) hg0
    have t8 := mul_eq_zero_of_right ((k 5*x 1^2) : ℝ) hg0
    have t9 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg0
    have t10 := mul_eq_zero_of_right ((k 0*x 0*z0 - k 1*x 0^2*z0) : ℝ) hg0
    have t11 := mul_eq_zero_of_right ((k 0*x 0*z1 - k 1*x 0^2*z1) : ℝ) hg0
    have c0_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    have c1_0 := mul_eq_zero_of_right ((k 0*x 0*z0 - k 0*x 0*z1) : ℝ) hg0
    have c2_0 := mul_eq_zero_of_right ((k 0*x 0*z0) : ℝ) hg0
    have c3_0 := mul_eq_zero_of_right ((k 0*x 0*z0 - k 0*x 0*z1) : ℝ) hg0
    have c4_0 := mul_eq_zero_of_right ((-k 0*x 0*z0 + k 0*x 0) : ℝ) hg0
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, c0_0, c1_0, c2_0, c3_0, c4_0]
  · have t0 := hU0
    have t1 := hU1
    have t2 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg0
    have t3 := mul_eq_zero_of_right ((k 2*x 0^2) : ℝ) hh0
    have t4 := mul_eq_zero_of_right ((k 3*x 0*x 1) : ℝ) hh0
    have t5 := mul_eq_zero_of_right ((k 4*x 0*x 1) : ℝ) hh0
    have t6 := mul_eq_zero_of_right ((k 5*x 1^2) : ℝ) hh0
    have c0_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    have c1_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    linarith [t0, t1, t2, t3, t4, t5, t6, c0_0, c1_0]
  · have hhs0 : 0 < 1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos hzp0 hU0)
    have t1 := (mul_pos hzp0 hN1)
    have t2 := mul_eq_zero_of_right ((k 2*x 0^2) : ℝ) hg0
    have t3 := mul_eq_zero_of_right ((k 3*x 0*x 1) : ℝ) hg0
    have t4 := mul_eq_zero_of_right ((k 4*x 0*x 1) : ℝ) hg0
    have t5 := mul_eq_zero_of_right ((k 5*x 1^2) : ℝ) hg0
    have t6 := mul_eq_zero_of_right ((k 0*x 0*z0 - k 1*x 0^2*z0) : ℝ) hg0
    have c0_0 := mul_eq_zero_of_right ((k 0*x 0*z0) : ℝ) hg0
    have c1_0 := mul_eq_zero_of_right ((k 0*x 0*z0) : ℝ) hg0
    linarith [t0, t1, t2, t3, t4, t5, t6, c0_0, c1_0]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hhs0 : 0 < -1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos hs0 hU0)
    have t1 := (mul_pos hhs0 hU0)
    have t2 := (mul_pos hhs0 hN1)
    have t3 := (mul_pos hs0 hU1)
    have t4 := (mul_pos hs0 hP0b)
    have t5 := (mul_pos hhs0 hP0b)
    linarith [t0, t1, t2, t3, t4, t5]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have t0 := hU0
    have t1 := hU1
    have t2 := hP0b
    have t3 := mul_eq_zero_of_right ((k 2*x 0^2) : ℝ) hh0
    have t4 := mul_eq_zero_of_right ((k 3*x 0*x 1) : ℝ) hh0
    have t5 := mul_eq_zero_of_right ((k 4*x 0*x 1) : ℝ) hh0
    have t6 := mul_eq_zero_of_right ((k 5*x 1^2) : ℝ) hh0
    linarith [t0, t1, t2, t3, t4, t5, t6]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hhs0 : 0 < 1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hU0)
    have t1 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hhs0) hU0)
    have t2 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs0) hU0)
    have t3 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hU0)
    have t4 := (mul_pos (mul_pos (mul_pos hzp1 hgs0) hhs0) hU0)
    have t5 := (mul_pos (mul_pos (mul_pos hs1 hs1) hgs0) hU0)
    have t6 := (mul_pos (mul_pos (mul_pos hs1 hgs0) hhs0) hU0)
    have t7 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hN1)
    have t8 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs0) hN1)
    have t9 := (mul_pos (mul_pos (mul_pos hs1 hs1) hgs0) hN1)
    have t10 := (mul_pos hgs0 hP0b)
    have t11 := (mul_pos (mul_pos hs0 hhs0) hP0b)
    have t12 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hP0b)
    have t13 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs0) hP0b)
    have t14 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hP0b)
    have t15 := (mul_pos (mul_pos (mul_pos hs1 hs1) hgs0) hP0b)
    have t16 := (mul_pos (mul_pos (mul_pos hs1 hgs0) hhs0) hP0b)
    have t17 := (mul_pos (mul_pos hgs0 hhs0) hkp2)
    have t18 := (mul_pos (mul_pos (mul_pos hzp0 hgs0) hhs0) hkp5)
    have t19 := (mul_pos (mul_pos (mul_pos hs0 hgs0) hhs0) hkp5)
    have t20 := (mul_pos (mul_pos (mul_pos hs1 hhs0) hhs0) hkp5)
    have t21 := (mul_pos (mul_pos (mul_pos hhs0 hhs0) hhs0) hkp5)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21]

set_option maxHeartbeats 20000000 in
theorem case_130_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0 - k 3*x 0*x 1 - k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 - k 5*x 1^2*z0 + k 5*x 1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0 - k 3*x 0*x 1 - k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 - k 5*x 1^2*z0 + k 5*x 1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0 + k 3*x 0*x 1 + k 4*x 0*x 1*z0 - k 4*x 0*x 1) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp2)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp5)
  have t6 := (mul_pos (mul_pos hs0 hs0) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6]

set_option maxHeartbeats 20000000 in
theorem case_130_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 0*x 1) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - k 2*x 0^2*z0^2 + k 2*x 0^2 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - k 2*x 0^2*z0^2 + k 2*x 0^2*z0 + k 3*x 0*x 1*z0*z1 - k 3*x 0*x 1*z0 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((k 2*x 0^2*z0^2 - k 2*x 0^2*z1 - k 3*x 0*x 1*z0*z1 + k 3*x 0*x 1*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hU0)
  have t1 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hU0)
  have t2 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hs1) hU0)
  have t3 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hzp1) hU0)
  have t4 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hU1)
  have t5 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hzp0) hs1) hU1)
  have t6 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hs1) hU1)
  have t7 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hkp1)
  have t8 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hs1) hkp1)
  have t9 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hkp2)
  have t10 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp2)
  have t11 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hs1) hkp2)
  have t12 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hs1) hkp2)
  have t13 := (mul_pos (mul_pos hs1 hs1) hkp5)
  have t14 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hkp5)
  have t15 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hkp5)
  have t16 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hs1) hkp5)
  have t17 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hs1) hkp5)
  have t18 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hzp1) hs1) hkp5)
  have t19 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hs1) hkp5)
  have t20 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hs1) hkp5)
  have t21 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hs1) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21]

set_option maxHeartbeats 20000000 in
theorem case_130_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 3 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 3 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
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

theorem atmostone_130 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![1, 1], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_130_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_130_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_130_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_130_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_130_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_130_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_130_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_130_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

set_option maxHeartbeats 20000000 in
theorem case_131_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2*z1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2*z1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  rcases lt_trichotomy ((-z0^2 + z0) : ℝ) 0 with hg0 | hg0 | hg0 <;> rcases lt_trichotomy ((-z0 + z1) : ℝ) 0 with hh0 | hh0 | hh0
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hhs0 : 0 < -1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos (mul_pos hs0 hzp1) hN0)
    have t1 := (mul_pos (mul_pos hs0 hgs0) hN0)
    have t2 := (mul_pos (mul_pos hs0 hhs0) hN0)
    have t3 := (mul_pos (mul_pos hzp1 hgs0) hN0)
    have t4 := (mul_pos (mul_pos hgs0 hhs0) hN0)
    linarith [t0, t1, t2, t3, t4]
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have t0 := (mul_pos (mul_pos hzp0 hs1) hN0)
    have t1 := (mul_pos (mul_pos hzp1 hgs0) hN0)
    have t2 := (mul_pos (mul_pos hs1 hgs0) hN0)
    have t3 := (mul_pos (mul_pos hzp0 hs0) hU0)
    have t4 := (mul_pos (mul_pos hzp1 hgs0) hN1)
    have t5 := (mul_pos (mul_pos hzp0 hs1) hU1)
    have t6 := (mul_pos (mul_pos hzp0 hgs0) hP0a)
    have t7 := (mul_pos (mul_pos hs0 hgs0) hP0a)
    have t8 := (mul_pos (mul_pos hs0 hgs0) hP0b)
    have t9 := mul_eq_zero_of_right ((k 2*x 0^2*z0) : ℝ) hh0
    have t10 := mul_eq_zero_of_right ((k 3*x 1^2*z0) : ℝ) hh0
    have t11 := mul_eq_zero_of_right ((k 4*x 0*x 1*z0) : ℝ) hh0
    have t12 := mul_eq_zero_of_right ((k 5*x 1^2*z0) : ℝ) hh0
    have t13 := mul_eq_zero_of_right ((k 0*x 0*z0 - k 1*x 0^2*z0) : ℝ) hh0
    have t14 := mul_eq_zero_of_right ((k 0*x 0*z0^2 - k 1*x 0^2*z0^3) : ℝ) hh0
    have t15 := mul_eq_zero_of_right ((k 2*x 0^2*z0^2) : ℝ) hh0
    have t16 := mul_eq_zero_of_right ((k 3*x 1^2*z0^2) : ℝ) hh0
    have t17 := mul_eq_zero_of_right ((k 4*x 0*x 1*z0^2) : ℝ) hh0
    have t18 := mul_eq_zero_of_right ((k 5*x 1^2*z0^2) : ℝ) hh0
    have t19 := mul_eq_zero_of_right ((k 0*x 0*z0^2 - k 1*x 0^2*z0^2) : ℝ) hh0
    have t20 := mul_eq_zero_of_right ((k 0*x 0*z0^3 - k 1*x 0^2*z0^4) : ℝ) hh0
    have t21 := mul_eq_zero_of_right ((k 2*x 0^2*z0*z1) : ℝ) hh0
    have t22 := mul_eq_zero_of_right ((k 3*x 1^2*z0*z1) : ℝ) hh0
    have t23 := mul_eq_zero_of_right ((k 4*x 0*x 1*z0*z1) : ℝ) hh0
    have t24 := mul_eq_zero_of_right ((k 5*x 1^2*z0*z1) : ℝ) hh0
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24]
  · have hgs0 : 0 < -1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hhs0 : 0 < 1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos (mul_pos hzp0 hs0) hP0a)
    have t1 := (mul_pos (mul_pos hzp0 hgs0) hP0a)
    have t2 := (mul_pos (mul_pos hs1 hgs0) hP0a)
    have t3 := (mul_pos (mul_pos hgs0 hhs0) hP0a)
    linarith [t0, t1, t2, t3]
  · have hhs0 : 0 < -1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos hs0 hU0)
    have t1 := (mul_pos hhs0 hU0)
    have t2 := (mul_pos hhs0 hN1)
    have t3 := (mul_pos hs0 hU1)
    have t4 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg0
    have t5 := mul_eq_zero_of_right ((k 0*x 0*z1 - k 1*x 0^2*z1) : ℝ) hg0
    have c0_0 := mul_eq_zero_of_right ((-k 0*x 0*z0 + k 0*x 0) : ℝ) hg0
    have c1_0 := mul_eq_zero_of_right ((k 0*x 0*z0 - k 0*x 0*z1) : ℝ) hg0
    have c2_0 := mul_eq_zero_of_right ((k 0*x 0*z0 - k 0*x 0*z1) : ℝ) hg0
    have c3_0 := mul_eq_zero_of_right ((-k 0*x 0*z0 + k 0*x 0) : ℝ) hg0
    linarith [t0, t1, t2, t3, t4, t5, c0_0, c1_0, c2_0, c3_0]
  · have t0 := hU0
    have t1 := hU1
    have t2 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg0
    have t3 := mul_eq_zero_of_right ((k 2*x 0^2) : ℝ) hh0
    have t4 := mul_eq_zero_of_right ((k 3*x 1^2) : ℝ) hh0
    have t5 := mul_eq_zero_of_right ((k 4*x 0*x 1) : ℝ) hh0
    have t6 := mul_eq_zero_of_right ((k 5*x 1^2) : ℝ) hh0
    have c0_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    have c1_0 := mul_eq_zero_of_right ((k 0*x 0) : ℝ) hg0
    linarith [t0, t1, t2, t3, t4, t5, t6, c0_0, c1_0]
  · have hhs0 : 0 < 1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos hzp0 hN0)
    have t1 := (mul_pos hzp0 hN1)
    have t2 := mul_eq_zero_of_right ((k 0*x 0 - k 1*x 0^2) : ℝ) hg0
    have t3 := mul_eq_zero_of_right ((k 0*x 0*z0 - k 1*x 0^2*z0) : ℝ) hg0
    have c0_0 := mul_eq_zero_of_right ((k 0*x 0*z0) : ℝ) hg0
    have c1_0 := mul_eq_zero_of_right ((k 0*x 0*z0) : ℝ) hg0
    linarith [t0, t1, t2, t3, c0_0, c1_0]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hhs0 : 0 < -1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos hs0 hU0)
    have t1 := (mul_pos hhs0 hU0)
    have t2 := (mul_pos hhs0 hN1)
    have t3 := (mul_pos hs0 hU1)
    have t4 := (mul_pos hs0 hP0b)
    have t5 := (mul_pos hhs0 hP0b)
    linarith [t0, t1, t2, t3, t4, t5]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have t0 := hU0
    have t1 := hU1
    have t2 := hP0b
    have t3 := mul_eq_zero_of_right ((k 2*x 0^2) : ℝ) hh0
    have t4 := mul_eq_zero_of_right ((k 3*x 1^2) : ℝ) hh0
    have t5 := mul_eq_zero_of_right ((k 4*x 0*x 1) : ℝ) hh0
    have t6 := mul_eq_zero_of_right ((k 5*x 1^2) : ℝ) hh0
    linarith [t0, t1, t2, t3, t4, t5, t6]
  · have hgs0 : 0 < 1 * ((-z0^2 + z0) : ℝ) := by linarith
    have hP0a := mul_pos hkp0 hgs0
    have hP0b := mul_pos hkp1 hgs0
    have hhs0 : 0 < 1 * ((-z0 + z1) : ℝ) := by linarith
    have t0 := (mul_pos (mul_pos hzp1 hhs0) hU0)
    have t1 := (mul_pos (mul_pos hs1 hs1) hU0)
    have t2 := (mul_pos (mul_pos hhs0 hhs0) hU0)
    have t3 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hU0)
    have t4 := (mul_pos (mul_pos (mul_pos hzp0 hgs0) hgs0) hU0)
    have t5 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hU0)
    have t6 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hU0)
    have t7 := (mul_pos (mul_pos (mul_pos hs0 hgs0) hhs0) hU0)
    have t8 := (mul_pos (mul_pos (mul_pos hzp1 hzp1) hs1) hU0)
    have t9 := (mul_pos (mul_pos (mul_pos hs1 hgs0) hgs0) hU0)
    have t10 := (mul_pos (mul_pos (mul_pos hs1 hgs0) hhs0) hU0)
    have t11 := (mul_pos (mul_pos (mul_pos hgs0 hgs0) hhs0) hU0)
    have t12 := (mul_pos (mul_pos (mul_pos hhs0 hhs0) hhs0) hU0)
    have t13 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hN1)
    have t14 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hN1)
    have t15 := (mul_pos (mul_pos (mul_pos hs1 hgs0) hhs0) hN1)
    have t16 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hgs0) hU1)
    have t17 := (mul_pos (mul_pos (mul_pos hs1 hs1) hgs0) hU1)
    have t18 := (mul_pos (mul_pos (mul_pos hs1 hgs0) hhs0) hU1)
    have t19 := (mul_pos (mul_pos (mul_pos hzp0 hzp1) hgs0) hP0b)
    have t20 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hP0b)
    have t21 := (mul_pos (mul_pos (mul_pos hs0 hs0) hgs0) hP0b)
    have t22 := (mul_pos (mul_pos (mul_pos hs0 hs0) hhs0) hP0b)
    have t23 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hzp1) hP0b)
    have t24 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hP0b)
    have t25 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hgs0) hP0b)
    have t26 := (mul_pos (mul_pos (mul_pos hzp1 hgs0) hgs0) hP0b)
    have t27 := (mul_pos (mul_pos (mul_pos hs1 hs1) hs1) hP0b)
    have t28 := (mul_pos (mul_pos (mul_pos hs1 hgs0) hgs0) hP0b)
    have t29 := (mul_pos (mul_pos (mul_pos hs1 hhs0) hhs0) hP0b)
    have t30 := (mul_pos (mul_pos (mul_pos hgs0 hhs0) hhs0) hP0b)
    have t31 := (mul_pos (mul_pos (mul_pos hs0 hgs0) hhs0) hkp2)
    have t32 := (mul_pos (mul_pos (mul_pos hzp1 hgs0) hhs0) hkp2)
    have t33 := (mul_pos (mul_pos (mul_pos hs1 hgs0) hhs0) hkp2)
    have t34 := (mul_pos (mul_pos hhs0 hhs0) hkp3)
    have t35 := (mul_pos (mul_pos (mul_pos hhs0 hhs0) hhs0) hkp3)
    have t36 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hhs0) hkp4)
    have t37 := (mul_pos (mul_pos (mul_pos hs1 hgs0) hhs0) hkp4)
    have t38 := (mul_pos (mul_pos hhs0 hhs0) hkp5)
    have t39 := (mul_pos (mul_pos (mul_pos hhs0 hhs0) hhs0) hkp5)
    linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39]

set_option maxHeartbeats 20000000 in
theorem case_131_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 - k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2 - k 5*x 1^2*z0 + k 5*x 1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 - k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2 - k 5*x 1^2*z0 + k 5*x 1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 + k 4*x 0*x 1*z0 - k 4*x 0*x 1) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := (mul_pos (mul_pos hzp0 hzp0) hU0)
  have t1 := (mul_pos (mul_pos hzp0 hs0) hU0)
  have t2 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hkp1)
  have t4 := (mul_pos (mul_pos hzp0 hs0) hkp2)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp3)
  have t6 := (mul_pos (mul_pos hs0 hs0) hkp3)
  have t7 := (mul_pos (mul_pos hzp0 hs0) hkp5)
  have t8 := (mul_pos (mul_pos hs0 hs0) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8]

set_option maxHeartbeats 20000000 in
theorem case_131_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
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
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0^2) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2*z1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0^2*z0^2 + k 1*x 0^2 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 1*x 0^2*z0^2 + k 1*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2*z1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hzp0 hs0) hN1)
  have t1 := (mul_pos (mul_pos hs0 hs0) hN1)
  have t2 := (mul_pos (mul_pos hzp0 hzp0) hU1)
  have t3 := (mul_pos (mul_pos hzp0 hs0) hU1)
  have t4 := (mul_pos hs0 hkp2)
  have t5 := (mul_pos (mul_pos hzp0 hs0) hkp2)
  have t6 := (mul_pos (mul_pos hzp0 hs1) hkp2)
  have t7 := (mul_pos (mul_pos hs0 hs1) hkp3)
  have t8 := (mul_pos (mul_pos hzp1 hs1) hkp3)
  have t9 := (mul_pos hs0 hkp4)
  have t10 := (mul_pos hs1 hkp5)
  have t11 := (mul_pos (mul_pos hs0 hs1) hkp5)
  have t12 := (mul_pos (mul_pos hs1 hs1) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12]

set_option maxHeartbeats 20000000 in
theorem case_131_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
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

theorem atmostone_131 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![1, 0], ![2, 0], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![2, 0], ![1, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_131_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_131_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_131_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_131_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_131_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_131_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_131_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_131_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

end CSTR.Cert2_7
