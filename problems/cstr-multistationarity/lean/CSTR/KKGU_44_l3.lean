import CSTR.Field

namespace CSTR.KKGU_44

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_44_cmpm_2 (z0 z1 z2 K0 K1 K2 K3 K4 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hkp4 : 0 < K4) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((K0*z0 - K0 - K1*z1*z2 + K1 + K2*z0*z1 - K2 - K3*z2^2 + K3 + K4*z0*z1 - K4) : ℝ)) (hU0 : 0 < ((K1*z0 - K1*z1*z2 + K2*z0*z1 - K2*z0 + K3*z0 - K3*z2^2 + K4*z0*z1 - K4*z0) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < 1 * (z1 - 1)) (hN1 : 0 < ((K0*z0 - K0 - K1*z1*z2 + K1 - K2*z0*z1 + K2 + K3*z2^2 - K3) : ℝ)) (hU1 : 0 < ((K0*z0 - K0*z1 - K1*z1*z2 + K1*z1 - K2*z0*z1 + K2*z1 - K3*z1 + K3*z2^2) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < -1 * (z2 - 1)) (hN2 : 0 < ((-K0*z0 + K0 + K1*z1*z2 - K1 - 2*K2*z0*z1 + 2*K2 + 2*K3*z2^2 - 2*K3) : ℝ)) (hU2 : 0 < ((-K0*z0 + K0*z2 + K1*z1*z2 - K1*z2 - 2*K2*z0*z1 + 2*K2*z2 + 2*K3*z2^2 - 2*K3*z2) : ℝ)) (hc2 : 0 < ((-z1*z2 + z2) : ℝ)) (hn0 : 0 ≤ ((z1 - 1) : ℝ)) (hn1 : 0 ≤ ((z1 - z2) : ℝ)) : False := by
  have t0 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp2) hn0) (le_of_lt hN1)) (le_of_lt hkp0)) (le_of_lt hkp4))
  have t1 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hc2) hN2) hkp0) hkp4)
  have t2 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hc2) hN2) hkp0) hkp4)
  have t3 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hc2) hkp0) hkp0) hkp4)
  have t4 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hzp2) hkp0) hkp0) hkp4)
  have t5 := (mul_pos (mul_pos (mul_pos (mul_pos hs2 hc2) hkp0) hkp1) hkp4)
  have t6 := (mul_pos (mul_pos (mul_pos (mul_pos hc2 hc2) hkp0) hkp1) hkp4)
  have key : (0:ℝ) < 0 := by linear_combination (4/3 : ℝ) * t0 + (2/3 : ℝ) * t1 + (2/3 : ℝ) * t2 + (2 : ℝ) * t3 + (2 : ℝ) * t4 + (2 : ℝ) * t5 + (2 : ℝ) * t6
  exact absurd key (lt_irrefl 0)

end CSTR.KKGU_44
