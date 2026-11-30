import CSTR.Field

namespace CSTR.KKGH_1710

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_1710_cmmm_2 (z0 z1 z2 K0 K1 K2 K3 K4 K5 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hkp4 : 0 < K4) (hkp5 : 0 < K5) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((K0*z0 - K0 - K1*z1*z2 + K1 + K2*z0*z1 - K2 - K3*z2 + K3 + K4*z0*z2 - K4 - K5*z1 + K5) : ℝ)) (hU0 : 0 < ((K1*z0 - K1*z1*z2 + K2*z0*z1 - K2*z0 + K3*z0 - K3*z2 + K4*z0*z2 - K4*z0 + K5*z0 - K5*z1) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < -1 * (z1 - 1)) (hN1 : 0 < ((-K0*z0 + K0 + K1*z1*z2 - K1 + K2*z0*z1 - K2 - K3*z2 + K3 - K4*z0*z2 + K4 + K5*z1 - K5) : ℝ)) (hU1 : 0 < ((-K0*z0 + K0*z1 + K1*z1*z2 - K1*z1 + K2*z0*z1 - K2*z1 + K3*z1 - K3*z2 - K4*z0*z2 + K4*z1) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < -1 * (z2 - 1)) (hN2 : 0 < ((-K0*z0 + K0 + K1*z1*z2 - K1 - K2*z0*z1 + K2 + K3*z2 - K3 + K4*z0*z2 - K4 - K5*z1 + K5) : ℝ)) (hU2 : 0 < ((-K0*z0 + K0*z2 + K1*z1*z2 - K1*z2 - K2*z0*z1 + K2*z2 + K4*z0*z2 - K4*z2 - K5*z1 + K5*z2) : ℝ)) (hc2 : 0 < ((z0*z2 - z2) : ℝ)) (hn0 : 0 ≤ ((z0 - z1*z2) : ℝ)) (hn1 : 0 ≤ ((-z1*z2 + z2) : ℝ)) : False := by
  have t0 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn1) (le_of_lt hN2)) (le_of_lt hkp2)) (le_of_lt hkp2))
  have t1 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hc2) hN2) hkp2) hkp2)
  have key : (0:ℝ) < 0 := by linear_combination (1 : ℝ) * t0 + (1 : ℝ) * t1
  exact absurd key (lt_irrefl 0)

end CSTR.KKGH_1710
