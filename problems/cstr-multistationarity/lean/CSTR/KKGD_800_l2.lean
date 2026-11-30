import CSTR.Field

namespace CSTR.KKGD_800

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_800_cmmm_1 (z0 z1 z2 K0 K1 K2 K3 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((-K0*z0 + K0 + 2*K1*z0^2 - 2*K1 - 2*K3*z1*z2 + 2*K3) : ℝ)) (hU0 : 0 < ((2*K1*z0^2 - 2*K1*z0 + 2*K3*z0 - 2*K3*z1*z2) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < -1 * (z1 - 1)) (hN1 : 0 < ((-K1*z0^2 + K1 + K2*z1 - K2 + K3*z1*z2 - K3) : ℝ)) (hU1 : 0 < ((-K1*z0^2 + K1*z1 + K3*z1*z2 - K3*z1) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < -1 * (z2 - 1)) (hN2 : 0 < ((-K1*z0^2 + K1 - 2*K2*z1 + 2*K2 + K3*z1*z2 - K3) : ℝ)) (hU2 : 0 < ((-K1*z0^2 + K1*z2 - 2*K2*z1 + 2*K2*z2 + K3*z1*z2 - K3*z2) : ℝ)) (hc1 : 0 < ((-z0^2 + z1*z2) : ℝ)) (hn0 : 0 ≤ ((z0 - z1*z2) : ℝ)) : False := by
  have t0 := (mul_pos (mul_pos (mul_pos hc1 hN0) hkp0) hkp1)
  have t1 := (mul_pos (mul_pos (mul_pos hs0 hU0) hkp0) hkp0)
  have t2 := (mul_nonneg (mul_nonneg (mul_nonneg hn0 (le_of_lt hU0)) (le_of_lt hkp0)) (le_of_lt hkp0))
  have t3 := (mul_pos (mul_pos (mul_pos hc1 hN1) hkp0) hkp1)
  have t4 := (mul_nonneg (mul_nonneg (mul_nonneg hn0 (le_of_lt hN1)) (le_of_lt hkp0)) (le_of_lt hkp0))
  have t5 := (mul_pos (mul_pos (mul_pos hc1 hN2) hkp0) hkp1)
  have t6 := (mul_nonneg (mul_nonneg (mul_nonneg hn0 (le_of_lt hN2)) (le_of_lt hkp0)) (le_of_lt hkp0))
  have key : (0:ℝ) < 0 := by linear_combination (3/8 : ℝ) * t0 + (3/16 : ℝ) * t1 + (3/16 : ℝ) * t2 + (1/2 : ℝ) * t3 + (1/4 : ℝ) * t4 + (1/4 : ℝ) * t5 + (1/8 : ℝ) * t6
  exact absurd key (lt_irrefl 0)

end CSTR.KKGD_800
