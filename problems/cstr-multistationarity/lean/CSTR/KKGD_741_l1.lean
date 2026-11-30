import CSTR.Field

namespace CSTR.KKGD_741

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_741_cmpm_0 (z0 z1 z2 K0 K1 K2 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((K0*z0 - K0 + K1*z0*z1 - K1 - K2*z1*z2 + K2) : ℝ)) (hU0 : 0 < ((K1*z0*z1 - K1*z0 + K2*z0 - K2*z1*z2) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < 1 * (z1 - 1)) (hN1 : 0 < ((K0*z0 - K0 - K2*z1*z2 + K2) : ℝ)) (hU1 : 0 < ((K0*z0 - K0*z1 - K2*z1*z2 + K2*z1) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < -1 * (z2 - 1)) (hN2 : 0 < ((-K0*z0 + K0) : ℝ)) (hU2 : 0 < ((-K0*z0 + K0*z2) : ℝ)) (hc0 : 0 < ((1 - z1) : ℝ)) : False := by
  have t0 := (mul_pos (mul_pos (mul_pos hs1 hN0) hkp0) hkp1)
  have t1 := (mul_pos (mul_pos (mul_pos hc0 hN0) hkp0) hkp1)
  have key : (0:ℝ) < 0 := by linear_combination (1/2 : ℝ) * t0 + (1/2 : ℝ) * t1
  exact absurd key (lt_irrefl 0)

end CSTR.KKGD_741
