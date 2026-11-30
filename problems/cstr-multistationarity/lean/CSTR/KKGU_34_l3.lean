import CSTR.Field

namespace CSTR.KKGU_34

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_34_cmmp_2 (z0 z1 z2 K0 K1 K2 K3 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((K0*z0 - K0 - K1*z1^2 + K1 + K2*z0*z2 - K2 - 2*K3*z1*z2 + 2*K3) : ℝ)) (hU0 : 0 < ((K1*z0 - K1*z1^2 + K2*z0*z2 - K2*z0 + 2*K3*z0 - 2*K3*z1*z2) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < -1 * (z1 - 1)) (hN1 : 0 < ((-2*K0*z0 + 2*K0 + 2*K1*z1^2 - 2*K1 - K2*z0*z2 + K2 + K3*z1*z2 - K3) : ℝ)) (hU1 : 0 < ((-2*K0*z0 + 2*K0*z1 + 2*K1*z1^2 - 2*K1*z1 - K2*z0*z2 + K2*z1 + K3*z1*z2 - K3*z1) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < 1 * (z2 - 1)) (hN2 : 0 < ((-K2*z0*z2 + K2 - K3*z1*z2 + K3) : ℝ)) (hU2 : 0 < ((-K2*z0*z2 + K2*z2 - K3*z1*z2 + K3*z2) : ℝ)) (hn0 : 0 ≤ ((z2 - 1) : ℝ)) (hn1 : 0 ≤ ((z1*z2 - 1) : ℝ)) : False := by
  have t0 := (mul_pos hN0 hkp2)
  have t1 := (mul_pos (mul_pos hzp1 hN1) hkp2)
  have t2 := (mul_pos (mul_pos hs1 hN1) hkp2)
  have t3 := (mul_pos (mul_pos hzp1 hN2) hkp2)
  have t4 := (mul_pos (mul_pos hs1 hN2) hkp2)
  have t5 := (mul_nonneg (mul_nonneg hn1 (le_of_lt hkp2)) (le_of_lt hkp3))
  have key : (0:ℝ) < 0 := by linear_combination (1/2 : ℝ) * t0 + (1/4 : ℝ) * t1 + (1/4 : ℝ) * t2 + (1/4 : ℝ) * t3 + (1/4 : ℝ) * t4 + (1 : ℝ) * t5
  exact absurd key (lt_irrefl 0)

end CSTR.KKGU_34
