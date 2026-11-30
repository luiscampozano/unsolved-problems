import CSTR.Field
import CSTR.KKCA_1331_l1
import CSTR.KKCA_1331_l2
import CSTR.KKCA_1331_l3
import CSTR.KKCA_1331_l4
import CSTR.KKCA_1331_l5
import CSTR.KKCA_1331_l6
import CSTR.KKCA_1331_l7
import CSTR.KKCA_1331_l8

namespace CSTR.KKCA_1331

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem case_1331_cmmm (k : Fin 6 → ℝ) (u d x y : Fin 3 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![1, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 1], ![0, 1, 0], ![0, 0, 2]] : Fin 6 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0], ![0, 0, 2], ![0, 1, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![1, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 1], ![0, 1, 0], ![0, 0, 2]] : Fin 6 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0], ![0, 0, 2], ![0, 1, 0]] k u d y i = 0) (h0 : y 0 < x 0) (h1 : y 1 < x 1) (h2 : y 2 < x 2) : False := by
  have := hk 0; have := hx 0; have := hy 0; have := hx 1; have := hy 1; have := hx 2; have := hy 2
  have Ex0 : u 0 - d 0 * x 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 = 0 := by have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey0 : u 0 - d 0 * y 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 = 0 := by have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex1 : u 1 - d 1 * x 1 + (1) * k 0 * x 0 ^ 1 * x 1 ^ 0 * x 2 ^ 0 + (-1) * k 1 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 + (-1) * k 2 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 + (1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 + (-1) * k 4 * x 0 ^ 0 * x 1 ^ 1 * x 2 ^ 0 + (1) * k 5 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 2 = 0 := by have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey1 : u 1 - d 1 * y 1 + (1) * k 0 * y 0 ^ 1 * y 1 ^ 0 * y 2 ^ 0 + (-1) * k 1 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 + (-1) * k 2 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 + (1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 + (-1) * k 4 * y 0 ^ 0 * y 1 ^ 1 * y 2 ^ 0 + (1) * k 5 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 2 = 0 := by have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ex2 : u 2 - d 2 * x 2 + (1) * k 2 * x 0 ^ 1 * x 1 ^ 1 * x 2 ^ 0 + (-1) * k 3 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 1 + (2) * k 4 * x 0 ^ 0 * x 1 ^ 1 * x 2 ^ 0 + (-2) * k 5 * x 0 ^ 0 * x 1 ^ 0 * x 2 ^ 2 = 0 := by have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have Ey2 : u 2 - d 2 * y 2 + (1) * k 2 * y 0 ^ 1 * y 1 ^ 1 * y 2 ^ 0 + (-1) * k 3 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 1 + (2) * k 4 * y 0 ^ 0 * y 1 ^ 1 * y 2 ^ 0 + (-2) * k 5 * y 0 ^ 0 * y 1 ^ 0 * y 2 ^ 2 = 0 := by have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  obtain ⟨z0, hz0, hzp0⟩ : ∃ z, y 0 = z * x 0 ∧ 0 < z := ⟨y 0 / x 0, by field_simp, div_pos (hy 0) (hx 0)⟩
  rw [hz0] at Ey0 Ey1 Ey2 h0
  have hs0 : 0 < -1 * (z0 - 1) := by have := lt_of_mul_lt_mul_right (show z0 * x 0 < 1 * x 0 by linarith) (le_of_lt (hx 0)); linarith
  obtain ⟨z1, hz1, hzp1⟩ : ∃ z, y 1 = z * x 1 ∧ 0 < z := ⟨y 1 / x 1, by field_simp, div_pos (hy 1) (hx 1)⟩
  rw [hz1] at Ey0 Ey1 Ey2 h1
  have hs1 : 0 < -1 * (z1 - 1) := by have := lt_of_mul_lt_mul_right (show z1 * x 1 < 1 * x 1 by linarith) (le_of_lt (hx 1)); linarith
  obtain ⟨z2, hz2, hzp2⟩ : ∃ z, y 2 = z * x 2 ∧ 0 < z := ⟨y 2 / x 2, by field_simp, div_pos (hy 2) (hx 2)⟩
  rw [hz2] at Ey0 Ey1 Ey2 h2
  have hs2 : 0 < -1 * (z2 - 1) := by have := lt_of_mul_lt_mul_right (show z2 * x 2 < 1 * x 2 by linarith) (le_of_lt (hx 2)); linarith
  have hkp0 : 0 < ((k 0*x 0) : ℝ) := by have := hk 0; positivity
  have hkp1 : 0 < ((k 1*x 0*x 1) : ℝ) := by have := hk 1; positivity
  have hkp2 : 0 < ((k 2*x 0*x 1) : ℝ) := by have := hk 2; positivity
  have hkp3 : 0 < ((k 3*x 2) : ℝ) := by have := hk 3; positivity
  have hkp4 : 0 < ((k 4*x 1) : ℝ) := by have := hk 4; positivity
  have hkp5 : 0 < ((k 5*x 2^2) : ℝ) := by have := hk 5; positivity
  have eN0 : ((-k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1 + k 3*x 2*z2 - k 3*x 2) : ℝ) = d 0 * x 0 * (z0 - 1) := by linear_combination Ey0 - Ex0
  have eU0 : ((-k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1*z0 - k 3*x 2*z0 + k 3*x 2*z2) : ℝ) = u 0 * (z0 - 1) := by linear_combination Ey0 - z0 * Ex0
  have hN0 : 0 < ((k 2*x 0*x 1*z0*z1 - k 2*x 0*x 1 - k 3*x 2*z2 + k 3*x 2) : ℝ) := by have := mul_pos (mul_pos (hd 0) (hx 0)) hs0; linear_combination this + (1 : ℝ) * eN0
  have hU0 : 0 < ((k 2*x 0*x 1*z0*z1 - k 2*x 0*x 1*z0 + k 3*x 2*z0 - k 3*x 2*z2) : ℝ) := by have := mul_pos (hu 0) hs0; linear_combination this + (1 : ℝ) * eU0
  have eN1 : ((k 0*x 0*z0 - k 0*x 0 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1 - k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1 + k 3*x 2*z2 - k 3*x 2 - k 4*x 1*z1 + k 4*x 1 + k 5*x 2^2*z2^2 - k 5*x 2^2) : ℝ) = d 1 * x 1 * (z1 - 1) := by linear_combination Ey1 - Ex1
  have eU1 : ((k 0*x 0*z0 - k 0*x 0*z1 - k 1*x 0*x 1*z0*z1 + k 1*x 0*x 1*z1 - k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1*z1 - k 3*x 2*z1 + k 3*x 2*z2 - k 5*x 2^2*z1 + k 5*x 2^2*z2^2) : ℝ) = u 1 * (z1 - 1) := by linear_combination Ey1 - z1 * Ex1
  have hN1 : 0 < ((-k 0*x 0*z0 + k 0*x 0 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1 + k 2*x 0*x 1*z0*z1 - k 2*x 0*x 1 - k 3*x 2*z2 + k 3*x 2 + k 4*x 1*z1 - k 4*x 1 - k 5*x 2^2*z2^2 + k 5*x 2^2) : ℝ) := by have := mul_pos (mul_pos (hd 1) (hx 1)) hs1; linear_combination this + (1 : ℝ) * eN1
  have hU1 : 0 < ((-k 0*x 0*z0 + k 0*x 0*z1 + k 1*x 0*x 1*z0*z1 - k 1*x 0*x 1*z1 + k 2*x 0*x 1*z0*z1 - k 2*x 0*x 1*z1 + k 3*x 2*z1 - k 3*x 2*z2 + k 5*x 2^2*z1 - k 5*x 2^2*z2^2) : ℝ) := by have := mul_pos (hu 1) hs1; linear_combination this + (1 : ℝ) * eU1
  have eN2 : ((k 2*x 0*x 1*z0*z1 - k 2*x 0*x 1 - k 3*x 2*z2 + k 3*x 2 + 2*k 4*x 1*z1 - 2*k 4*x 1 - 2*k 5*x 2^2*z2^2 + 2*k 5*x 2^2) : ℝ) = d 2 * x 2 * (z2 - 1) := by linear_combination Ey2 - Ex2
  have eU2 : ((k 2*x 0*x 1*z0*z1 - k 2*x 0*x 1*z2 + 2*k 4*x 1*z1 - 2*k 4*x 1*z2 - 2*k 5*x 2^2*z2^2 + 2*k 5*x 2^2*z2) : ℝ) = u 2 * (z2 - 1) := by linear_combination Ey2 - z2 * Ex2
  have hN2 : 0 < ((-k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1 + k 3*x 2*z2 - k 3*x 2 - 2*k 4*x 1*z1 + 2*k 4*x 1 + 2*k 5*x 2^2*z2^2 - 2*k 5*x 2^2) : ℝ) := by have := mul_pos (mul_pos (hd 2) (hx 2)) hs2; linear_combination this + (1 : ℝ) * eN2
  have hU2 : 0 < ((-k 2*x 0*x 1*z0*z1 + k 2*x 0*x 1*z2 - 2*k 4*x 1*z1 + 2*k 4*x 1*z2 + 2*k 5*x 2^2*z2^2 - 2*k 5*x 2^2*z2) : ℝ) := by have := mul_pos (hu 2) hs2; linear_combination this + (1 : ℝ) * eU2
  rcases lt_or_ge 0 ((-z0 + z2) : ℝ) with hc0 | hc0
  · exact cell_1331_cmmm_0 z0 z1 z2 ((k 0*x 0) : ℝ) ((k 1*x 0*x 1) : ℝ) ((k 2*x 0*x 1) : ℝ) ((k 3*x 2) : ℝ) ((k 4*x 1) : ℝ) ((k 5*x 2^2) : ℝ) hkp0 hkp1 hkp2 hkp3 hkp4 hkp5 hzp0 hs0 (by linear_combination hN0) (by linear_combination hU0) hzp1 hs1 (by linear_combination hN1) (by linear_combination hU1) hzp2 hs2 (by linear_combination hN2) (by linear_combination hU2) hc0
  · have hn0 : 0 ≤ ((z0 - z2) : ℝ) := by linarith
    rcases lt_or_ge 0 ((-z1 + z2^2) : ℝ) with hc1 | hc1
    · exact cell_1331_cmmm_1 z0 z1 z2 ((k 0*x 0) : ℝ) ((k 1*x 0*x 1) : ℝ) ((k 2*x 0*x 1) : ℝ) ((k 3*x 2) : ℝ) ((k 4*x 1) : ℝ) ((k 5*x 2^2) : ℝ) hkp0 hkp1 hkp2 hkp3 hkp4 hkp5 hzp0 hs0 (by linear_combination hN0) (by linear_combination hU0) hzp1 hs1 (by linear_combination hN1) (by linear_combination hU1) hzp2 hs2 (by linear_combination hN2) (by linear_combination hU2) hc1 hn0
    · have hn1 : 0 ≤ ((z1 - z2^2) : ℝ) := by linarith
      rcases lt_or_ge 0 ((-z0 + z2^2) : ℝ) with hc2 | hc2
      · exact cell_1331_cmmm_2 z0 z1 z2 ((k 0*x 0) : ℝ) ((k 1*x 0*x 1) : ℝ) ((k 2*x 0*x 1) : ℝ) ((k 3*x 2) : ℝ) ((k 4*x 1) : ℝ) ((k 5*x 2^2) : ℝ) hkp0 hkp1 hkp2 hkp3 hkp4 hkp5 hzp0 hs0 (by linear_combination hN0) (by linear_combination hU0) hzp1 hs1 (by linear_combination hN1) (by linear_combination hU1) hzp2 hs2 (by linear_combination hN2) (by linear_combination hU2) hc2 hn0 hn1
      · have hn2 : 0 ≤ ((z0 - z2^2) : ℝ) := by linarith
        rcases lt_or_ge 0 ((-z0*z1 + z2^2) : ℝ) with hc3 | hc3
        · exact cell_1331_cmmm_3 z0 z1 z2 ((k 0*x 0) : ℝ) ((k 1*x 0*x 1) : ℝ) ((k 2*x 0*x 1) : ℝ) ((k 3*x 2) : ℝ) ((k 4*x 1) : ℝ) ((k 5*x 2^2) : ℝ) hkp0 hkp1 hkp2 hkp3 hkp4 hkp5 hzp0 hs0 (by linear_combination hN0) (by linear_combination hU0) hzp1 hs1 (by linear_combination hN1) (by linear_combination hU1) hzp2 hs2 (by linear_combination hN2) (by linear_combination hU2) hc3 hn0 hn1 hn2
        · have hn3 : 0 ≤ ((z0*z1 - z2^2) : ℝ) := by linarith
          rcases lt_or_ge 0 ((-z0 + z1) : ℝ) with hc4 | hc4
          · exact cell_1331_cmmm_4 z0 z1 z2 ((k 0*x 0) : ℝ) ((k 1*x 0*x 1) : ℝ) ((k 2*x 0*x 1) : ℝ) ((k 3*x 2) : ℝ) ((k 4*x 1) : ℝ) ((k 5*x 2^2) : ℝ) hkp0 hkp1 hkp2 hkp3 hkp4 hkp5 hzp0 hs0 (by linear_combination hN0) (by linear_combination hU0) hzp1 hs1 (by linear_combination hN1) (by linear_combination hU1) hzp2 hs2 (by linear_combination hN2) (by linear_combination hU2) hc4 hn0 hn1 hn2 hn3
          · have hn4 : 0 ≤ ((z0 - z1) : ℝ) := by linarith
            rcases lt_or_ge 0 ((z1 - z2) : ℝ) with hc5 | hc5
            · exact cell_1331_cmmm_5 z0 z1 z2 ((k 0*x 0) : ℝ) ((k 1*x 0*x 1) : ℝ) ((k 2*x 0*x 1) : ℝ) ((k 3*x 2) : ℝ) ((k 4*x 1) : ℝ) ((k 5*x 2^2) : ℝ) hkp0 hkp1 hkp2 hkp3 hkp4 hkp5 hzp0 hs0 (by linear_combination hN0) (by linear_combination hU0) hzp1 hs1 (by linear_combination hN1) (by linear_combination hU1) hzp2 hs2 (by linear_combination hN2) (by linear_combination hU2) hc5 hn0 hn1 hn2 hn3 hn4
            · have hn5 : 0 ≤ ((-z1 + z2) : ℝ) := by linarith
              rcases lt_or_ge 0 ((-z0*z1 + z2) : ℝ) with hc6 | hc6
              · exact cell_1331_cmmm_6 z0 z1 z2 ((k 0*x 0) : ℝ) ((k 1*x 0*x 1) : ℝ) ((k 2*x 0*x 1) : ℝ) ((k 3*x 2) : ℝ) ((k 4*x 1) : ℝ) ((k 5*x 2^2) : ℝ) hkp0 hkp1 hkp2 hkp3 hkp4 hkp5 hzp0 hs0 (by linear_combination hN0) (by linear_combination hU0) hzp1 hs1 (by linear_combination hN1) (by linear_combination hU1) hzp2 hs2 (by linear_combination hN2) (by linear_combination hU2) hc6 hn0 hn1 hn2 hn3 hn4 hn5
              · have hn6 : 0 ≤ ((z0*z1 - z2) : ℝ) := by linarith
                exact cell_1331_cmmm_7 z0 z1 z2 ((k 0*x 0) : ℝ) ((k 1*x 0*x 1) : ℝ) ((k 2*x 0*x 1) : ℝ) ((k 3*x 2) : ℝ) ((k 4*x 1) : ℝ) ((k 5*x 2^2) : ℝ) hkp0 hkp1 hkp2 hkp3 hkp4 hkp5 hzp0 hs0 (by linear_combination hN0) (by linear_combination hU0) hzp1 hs1 (by linear_combination hN1) (by linear_combination hU1) hzp2 hs2 (by linear_combination hN2) (by linear_combination hU2) hn0 hn1 hn2 hn3 hn4 hn5 hn6

end CSTR.KKCA_1331
