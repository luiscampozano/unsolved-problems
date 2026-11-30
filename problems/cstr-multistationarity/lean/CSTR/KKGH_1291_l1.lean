import CSTR.Field

namespace CSTR.KKGH_1291

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_1291_cmmm_0 (z0 z1 z2 K0 K1 K2 K3 K4 K5 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hkp4 : 0 < K4) (hkp5 : 0 < K5) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((K2*z0*z1 - K2 - K3*z1 + K3 + K4*z0*z2 - K4 - K5*z2^2 + K5) : ℝ)) (hU0 : 0 < ((K2*z0*z1 - K2*z0 + K3*z0 - K3*z1 + K4*z0*z2 - K4*z0 + K5*z0 - K5*z2^2) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < -1 * (z1 - 1)) (hN1 : 0 < ((-K0*z0 + K0 + K1*z0*z1 - K1) : ℝ)) (hU1 : 0 < ((-K0*z0 + K0*z1 + K1*z0*z1 - K1*z1) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < -1 * (z2 - 1)) (hN2 : 0 < ((-K4*z0*z2 + K4 + K5*z2^2 - K5) : ℝ)) (hU2 : 0 < ((-K4*z0*z2 + K4*z2 + K5*z2^2 - K5*z2) : ℝ)) (hc0 : 0 < ((-z1 + z2^2) : ℝ)) : False := by
  have t0 := (mul_pos (mul_pos (mul_pos hzp2 hU0) hkp0) hkp4)
  have t1 := (mul_pos (mul_pos (mul_pos (mul_pos hzp2 hs2) hU0) hkp0) hkp4)
  have t2 := (mul_pos (mul_pos (mul_pos (mul_pos hs2 hs2) hU0) hkp0) hkp4)
  have t3 := (mul_pos (mul_pos (mul_pos hzp0 hU1) hkp3) hkp4)
  have t4 := (mul_pos (mul_pos (mul_pos hzp1 hU1) hkp4) hkp5)
  have t5 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hU1) hkp3) hkp4)
  have t6 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hU1) hkp3) hkp4)
  have t7 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hU1) hkp4) hkp5)
  have t8 := (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs1) hU1) hkp4) hkp5)
  have t9 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hkp0) hkp2) hkp4)
  have t10 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs2) hkp0) hkp4) hkp4)
  have t11 := (mul_pos (mul_pos (mul_pos (mul_pos hzp2 hc0) hkp0) hkp4) hkp5)
  have t12 := (mul_pos (mul_pos (mul_pos (mul_pos hs2 hc0) hkp0) hkp4) hkp5)
  have t13 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hkp1) hkp3) hkp4)
  have t14 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp1) hkp1) hkp4) hkp5)
  have key : (0:ℝ) < 0 := by linear_combination (1/8 : ℝ) * t0 + (1/8 : ℝ) * t1 + (1/8 : ℝ) * t2 + (1/8 : ℝ) * t3 + (1/8 : ℝ) * t4 + (1/8 : ℝ) * t5 + (1/8 : ℝ) * t6 + (1/8 : ℝ) * t7 + (1/8 : ℝ) * t8 + (1/8 : ℝ) * t9 + (1/8 : ℝ) * t10 + (1/8 : ℝ) * t11 + (1/8 : ℝ) * t12 + (1/8 : ℝ) * t13 + (1/8 : ℝ) * t14
  exact absurd key (lt_irrefl 0)

end CSTR.KKGH_1291
