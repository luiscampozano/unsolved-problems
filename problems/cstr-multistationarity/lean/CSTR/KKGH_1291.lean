import CSTR.KKGH_1291_c1
import CSTR.KKGH_1291_c2
import CSTR.KKGH_1291_c3
import CSTR.KKGH_1291_c4
import CSTR.KKGH_1291_c5
import CSTR.KKGH_1291_c6
import CSTR.KKGH_1291_c7
import CSTR.KKGH_1291_c8
import CSTR.KKGH_1291_c9
import CSTR.KKGH_1291_c10
import CSTR.KKGH_1291_c11
import CSTR.KKGH_1291_c12
import CSTR.KKGH_1291_c13

namespace CSTR.KKGH_1291

theorem atmostone_1291 (k : Fin 6 → ℝ) (u d x y : Fin 3 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![1, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 1, 0], ![1, 0, 1], ![0, 0, 2]] : Fin 6 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 2], ![1, 0, 1]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![1, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 1, 0], ![1, 0, 1], ![0, 0, 2]] : Fin 6 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 2], ![1, 0, 1]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1 <;> rcases lt_trichotomy (y 2) (x 2) with h2 | h2 | h2
  · exact (case_1291_cmmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2).elim
  · exact (case_1291_cmmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2).elim
  · exact (case_1291_cmmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2).elim
  · exact (case_1291_cmzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2).elim
  · exact (case_1291_cmzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2).elim
  · exact (case_1291_cmzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2).elim
  · exact (case_1291_cmpm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2).elim
  · exact (case_1291_cmpz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2).elim
  · exact (case_1291_cmpp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2).elim
  · exact (case_1291_czmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2).elim
  · exact (case_1291_czmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2).elim
  · exact (case_1291_czmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2).elim
  · exact (case_1291_czzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2).elim
  · funext i; fin_cases i <;> simp [h0, h1, h2]
  · exact (case_1291_czzm k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2).elim
  · exact (case_1291_czmp k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2).elim
  · exact (case_1291_czmz k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2.symm).elim
  · exact (case_1291_czmm k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2).elim
  · exact (case_1291_cmpp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2).elim
  · exact (case_1291_cmpz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm).elim
  · exact (case_1291_cmpm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2).elim
  · exact (case_1291_cmzp k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2).elim
  · exact (case_1291_cmzz k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2.symm).elim
  · exact (case_1291_cmzm k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2).elim
  · exact (case_1291_cmmp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2).elim
  · exact (case_1291_cmmz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm).elim
  · exact (case_1291_cmmm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2).elim

end CSTR.KKGH_1291
