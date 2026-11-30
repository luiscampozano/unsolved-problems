import CSTR.Field

namespace CSTR.KKGU_24

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_24_cmmp_1 (z0 z1 z2 K0 K1 K2 K3 K4 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hkp4 : 0 < K4) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((2*K2*z0^2 - 2*K2 - 2*K3*z1*z2 + 2*K3 + K4*z0*z2 - K4) : ℝ)) (hU0 : 0 < ((2*K2*z0^2 - 2*K2*z0 + 2*K3*z0 - 2*K3*z1*z2 + K4*z0*z2 - K4*z0) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < -1 * (z1 - 1)) (hN1 : 0 < ((-K0*z0 + K0 + K1*z0*z1 - K1 - K2*z0^2 + K2 + K3*z1*z2 - K3 - 2*K4*z0*z2 + 2*K4) : ℝ)) (hU1 : 0 < ((-K0*z0 + K0*z1 + K1*z0*z1 - K1*z1 - K2*z0^2 + K2*z1 + K3*z1*z2 - K3*z1 - 2*K4*z0*z2 + 2*K4*z1) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < 1 * (z2 - 1)) (hN2 : 0 < ((K2*z0^2 - K2 - K3*z1*z2 + K3 - K4*z0*z2 + K4) : ℝ)) (hU2 : 0 < ((K2*z0^2 - K2*z2 - K3*z1*z2 + K3*z2 - K4*z0*z2 + K4*z2) : ℝ)) (hc1 : 0 < ((-z1*z2 + z1) : ℝ)) (hn0 : 0 ≤ ((z2 - 1) : ℝ)) : False := by
  have t0 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp1) hn0) (le_of_lt hN1)) (le_of_lt hkp0)) (le_of_lt hkp0))
  have t1 := (mul_pos (mul_pos (mul_pos hc1 hU1) hkp0) hkp0)
  have t2 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs2) hkp0) hkp0) hkp1)
  have t3 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs2) hkp0) hkp0) hkp3)
  have t4 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hc1) hkp0) hkp0) hkp1)
  have t5 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hc1) hkp0) hkp0) hkp3)
  have t6 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hc1) hkp0) hkp0) hkp0)
  have t7 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hc1) hkp0) hkp0) hkp2)
  have t8 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hc1) hkp0) hkp0) hkp4)
  have key : (0:ℝ) < 0 := by linear_combination (1 : ℝ) * t0 + (1 : ℝ) * t1 + (1 : ℝ) * t2 + (1 : ℝ) * t3 + (1 : ℝ) * t4 + (1 : ℝ) * t5 + (1 : ℝ) * t6 + (1 : ℝ) * t7 + (2 : ℝ) * t8
  exact absurd key (lt_irrefl 0)

end CSTR.KKGU_24
