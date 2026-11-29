import CSTR.Injective

/-!
# At most one positive steady state: two-species three-reaction networks

Certificates of infeasibility found by linear programming and checked here by the kernel
(scripts/lean_certs2.py). No SMT solver is trusted.
-/

namespace CSTR.Cert2_8

open CSTR.Inj
set_option maxHeartbeats 20000000 in
theorem case_150_mm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![2, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![1, 1], ![2, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![2, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![1, 1], ![2, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 1 * x 0 ^ 1 * x 1 ^ 1 + (-2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 1 * y 0 ^ 1 * y 1 ^ 1 + (-2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 + (2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 + (2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z0 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2*z1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z0 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2*z1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1 + 2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2*z1 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z1 + 2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1 + 2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((k 0*x 0^2*z0^2 - k 0*x 0^2*z1 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z1 + 2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := hN0
  have t1 := hN1
  linarith [t0, t1]

set_option maxHeartbeats 20000000 in
theorem case_150_m0 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![2, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![1, 1], ![2, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![2, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![1, 1], ![2, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 = x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 1 * x 0 ^ 1 * x 1 ^ 1 + (-2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 1 * y 0 ^ 1 * y 1 ^ 1 + (-2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 + (2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 + (2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  rw [h1] at Ey0 Ey1
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0 - k 1*x 0*x 1 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 - k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2 - k 5*x 1^2*z0 + k 5*x 1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0 - k 1*x 0*x 1 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 - k 4*x 0*x 1*z0 + k 4*x 0*x 1) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2 - k 5*x 1^2*z0 + k 5*x 1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have zN1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0 + k 1*x 0*x 1 + 2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 + k 4*x 0*x 1*z0 - k 4*x 0*x 1) : ℝ) = 0 := by linear_combination Ey1 - Ex1
  have t0 := hN0
  have t1 := mul_eq_zero_of_right ((1) : ℝ) zN1
  linarith [t0, t1]

set_option maxHeartbeats 20000000 in
theorem case_150_mp (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![2, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![1, 1], ![2, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![2, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![1, 1], ![2, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : x 1 < y 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 1 * x 0 ^ 1 * x 1 ^ 1 + (-2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 1 * y 0 ^ 1 * y 1 ^ 1 + (-2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 + (2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 + (2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  obtain ⟨z0, hz0⟩ : ∃ z, y 0 = z * x 0 := ⟨y 0 / x 0, by field_simp⟩
  rw [hz0] at Ey0 Ey1 h0
  have hzp0 : 0 < z0 := by by_contra hc; push_neg at hc; nlinarith [hy 0, hx 0, hz0]
  have hs0 : 0 < -1 * (z0 - 1) := by nlinarith [hx 0]
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < 1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z0 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2*z1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < -1 * ((-k 0*x 0^2*z0^2 + k 0*x 0^2 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) := by rw [eN0]; have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linarith
  have hU0 : 0 < -1 * ((-k 0*x 0^2*z0^2 + k 0*x 0^2*z0 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1*z0 - 2*k 2*x 0^2*z0^2 + 2*k 2*x 0^2*z0 - 2*k 3*x 1^2*z0 + 2*k 3*x 1^2*z1^2 - k 4*x 0*x 1*z0*z1 + k 4*x 0*x 1*z0 - k 5*x 1^2*z0 + k 5*x 1^2*z1^2) : ℝ) := by rw [eU0]; have := mul_pos (hu 0) hs0; linarith
  have eN1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1 + 2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 0*x 0^2*z0^2 - k 0*x 0^2*z1 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z1 + 2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < 1 * ((k 0*x 0^2*z0^2 - k 0*x 0^2 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1 + 2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < 1 * ((k 0*x 0^2*z0^2 - k 0*x 0^2*z1 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z1 + 2*k 2*x 0^2*z0^2 - 2*k 2*x 0^2*z1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 + k 4*x 0*x 1*z0*z1 - k 4*x 0*x 1*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := (mul_pos (mul_pos hs0 hs0) hU0)
  have t1 := (mul_pos (mul_pos hs0 hs1) hU0)
  have t2 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs0) hU0)
  have t3 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hU0)
  have t4 := (mul_pos (mul_pos (mul_pos hzp0 hzp0) hs1) hU1)
  have t5 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hU1)
  have t6 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hkp0)
  have t7 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp0)
  have t8 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hkp0)
  have t9 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs0) hkp2)
  have t10 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp2)
  have t11 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hs1) hkp2)
  have t12 := (mul_pos (mul_pos hs0 hs0) hkp3)
  have t13 := (mul_pos (mul_pos (mul_pos hs0 hs0) hs1) hkp3)
  have t14 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hs1) hkp3)
  have t15 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hkp3)
  have t16 := (mul_pos (mul_pos hs0 hs1) hkp5)
  have t17 := (mul_pos (mul_pos (mul_pos hs0 hs0) hzp1) hkp5)
  have t18 := (mul_pos (mul_pos (mul_pos hs0 hs1) hs1) hkp5)
  have t19 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hs1) hkp5)
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19]

set_option maxHeartbeats 20000000 in
theorem case_150_zm (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![2, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![1, 1], ![2, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![2, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![1, 1], ![2, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) (h0 : y 0 = x 0) (h1 : y 1 < x 1) : False := by
  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 0 * x 0 ^ 2 * x 1 ^ 0 + (1) * k 1 * x 0 ^ 1 * x 1 ^ 1 + (-2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (-1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 0 * y 0 ^ 2 * y 1 ^ 0 + (1) * k 1 * y 0 ^ 1 * y 1 ^ 1 + (-2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (-1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 0; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 2 * x 1 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 + (2) * k 2 * x 0 ^ 2 * x 1 ^ 0 + (-2) * k 3 * x 0 ^ 0 * x 1 ^ 2 + (1) * k 4 * x 0 ^ 1 * x 1 ^ 1 + (-1) * k 5 * x 0 ^ 0 * x 1 ^ 2 = 0 := by have h := hfx 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 2 * y 1 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 + (2) * k 2 * y 0 ^ 2 * y 1 ^ 0 + (-2) * k 3 * y 0 ^ 0 * y 1 ^ 2 + (1) * k 4 * y 0 ^ 1 * y 1 ^ 1 + (-1) * k 5 * y 0 ^ 0 * y 1 ^ 2 = 0 := by have h := hfy 1; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith
  rw [h0] at Ey0 Ey1
  obtain ⟨z1, hz1⟩ : ∃ z, y 1 = z * x 1 := ⟨y 1 / x 1, by field_simp⟩
  rw [hz1] at Ey0 Ey1 h1
  have hzp1 : 0 < z1 := by by_contra hc; push_neg at hc; nlinarith [hy 1, hx 1, hz1]
  have hs1 : 0 < -1 * (z1 - 1) := by nlinarith [hx 1]
  have hkp0 : 0 < ((k 0*x 0^2) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0^2) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 1^2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 0*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 1^2) : ℝ) := by have := hk 5; positivity
  have zN0 : ((k 1*x 0*x 1*z1 - k 1*x 0*x 1 + 2*k 3*x 1^2*z1^2 - 2*k 3*x 1^2 - k 4*x 0*x 1*z1 + k 4*x 0*x 1 + k 5*x 1^2*z1^2 - k 5*x 1^2) : ℝ) = 0 := by linear_combination Ey0 - Ex0
  have eN1 : ((-k 1*x 0*x 1*z1 + k 1*x 0*x 1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0*x 1*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((-k 0*x 0^2*z1 + k 0*x 0^2 - 2*k 2*x 0^2*z1 + 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < -1 * ((-k 1*x 0*x 1*z1 + k 1*x 0*x 1 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2 + k 4*x 0*x 1*z1 - k 4*x 0*x 1 - k 5*x 1^2*z1^2 + k 5*x 1^2) : ℝ) := by rw [eN1]; have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linarith
  have hU1 : 0 < -1 * ((-k 0*x 0^2*z1 + k 0*x 0^2 - 2*k 2*x 0^2*z1 + 2*k 2*x 0^2 - 2*k 3*x 1^2*z1^2 + 2*k 3*x 1^2*z1 - k 5*x 1^2*z1^2 + k 5*x 1^2*z1) : ℝ) := by rw [eU1]; have := mul_pos (hu 1) hs1; linarith
  have t0 := hN1
  have t1 := mul_eq_zero_of_right ((1) : ℝ) zN0
  linarith [t0, t1]

theorem atmostone_150 (k : Fin 6 → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field (![![2, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![1, 1], ![2, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d x i = 0) (hfy : ∀ i, field (![![2, 0], ![1, 1], ![2, 0], ![0, 2], ![1, 1], ![0, 2]] : Fin 6 → Fin 2 → ℕ) ![![1, 1], ![2, 0], ![0, 2], ![2, 0], ![0, 2], ![1, 1]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1
  · exact (case_150_mm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_150_m0 k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_150_mp k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · exact (case_150_zm k u d x y hk hu hd hx hy hfx hfy h0 h1).elim
  · funext i; fin_cases i <;> simp [h0, h1]
  · exact (case_150_zm k u d y x hk hu hd hy hx hfy hfx h0.symm h1).elim
  · exact (case_150_mp k u d y x hk hu hd hy hx hfy hfx h0 h1).elim
  · exact (case_150_m0 k u d y x hk hu hd hy hx hfy hfx h0 h1.symm).elim
  · exact (case_150_mm k u d y x hk hu hd hy hx hfy hfx h0 h1).elim

end CSTR.Cert2_8
