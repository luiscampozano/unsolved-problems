import CSTR.Field
import CSTR.KKGH_799_l1
import CSTR.KKGH_799_l2
import CSTR.KKGH_799_l3
import CSTR.KKGH_799_l4
import CSTR.KKGH_799_l5

namespace CSTR.KKGH_799

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem chain_799_cmmm (z0 z1 z2 K0 K1 K2 K3 K4 K5 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hkp4 : 0 < K4) (hkp5 : 0 < K5) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((K0*z0 - K0 - K1*z1 + K1 + K2*z0 - K2 - K3*z1*z2 + K3 + 2*K4*z0^2 - 2*K4 - 2*K5*z2 + 2*K5) : ℝ)) (hU0 : 0 < ((K1*z0 - K1*z1 + K3*z0 - K3*z1*z2 + 2*K4*z0^2 - 2*K4*z0 + 2*K5*z0 - 2*K5*z2) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < -1 * (z1 - 1)) (hN1 : 0 < ((-K0*z0 + K0 + K1*z1 - K1 - K2*z0 + K2 + K3*z1*z2 - K3) : ℝ)) (hU1 : 0 < ((-K0*z0 + K0*z1 - K2*z0 + K2*z1 + K3*z1*z2 - K3*z1) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < -1 * (z2 - 1)) (hN2 : 0 < ((-K2*z0 + K2 + K3*z1*z2 - K3 - K4*z0^2 + K4 + K5*z2 - K5) : ℝ)) (hU2 : 0 < ((-K2*z0 + K2*z2 + K3*z1*z2 - K3*z2 - K4*z0^2 + K4*z2) : ℝ)) : False := by
  rcases lt_or_ge 0 ((-z0 + z1*z2) : ℝ) with hc0 | hc0
  · exact cell_799_cmmm_0 z0 z1 z2 K0 K1 K2 K3 K4 K5 hkp0 hkp1 hkp2 hkp3 hkp4 hkp5 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc0
  · have hn0 : 0 ≤ ((z0 - z1*z2) : ℝ) := by linarith
    rcases lt_or_ge 0 ((z0 - z1) : ℝ) with hc1 | hc1
    · exact cell_799_cmmm_1 z0 z1 z2 K0 K1 K2 K3 K4 K5 hkp0 hkp1 hkp2 hkp3 hkp4 hkp5 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc1 hn0
    · have hn1 : 0 ≤ ((-z0 + z1) : ℝ) := by linarith
      rcases lt_or_ge 0 ((z0 - z2) : ℝ) with hc2 | hc2
      · exact cell_799_cmmm_2 z0 z1 z2 K0 K1 K2 K3 K4 K5 hkp0 hkp1 hkp2 hkp3 hkp4 hkp5 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc2 hn0 hn1
      · have hn2 : 0 ≤ ((-z0 + z2) : ℝ) := by linarith
        rcases lt_or_ge 0 ((-z0^2 + z2) : ℝ) with hc3 | hc3
        · exact cell_799_cmmm_3 z0 z1 z2 K0 K1 K2 K3 K4 K5 hkp0 hkp1 hkp2 hkp3 hkp4 hkp5 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc3 hn0 hn1 hn2
        · have hn3 : 0 ≤ ((z0^2 - z2) : ℝ) := by linarith
          exact cell_799_cmmm_4 z0 z1 z2 K0 K1 K2 K3 K4 K5 hkp0 hkp1 hkp2 hkp3 hkp4 hkp5 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hn0 hn1 hn2 hn3

end CSTR.KKGH_799
