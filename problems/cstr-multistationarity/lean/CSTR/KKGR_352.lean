import CSTR.KKGR_352_c1
import CSTR.KKGR_352_c2
import CSTR.KKGR_352_c3
import CSTR.KKGR_352_c4
import CSTR.KKGR_352_c5
import CSTR.KKGR_352_c6
import CSTR.KKGR_352_c7
import CSTR.KKGR_352_c8
import CSTR.KKGR_352_c9
import CSTR.KKGR_352_c10
import CSTR.KKGR_352_c11
import CSTR.KKGR_352_c12
import CSTR.KKGR_352_c13
import CSTR.KKGR_352_c14
import CSTR.KKGR_352_c15
import CSTR.KKGR_352_c16
import CSTR.KKGR_352_c17
import CSTR.KKGR_352_c18
import CSTR.KKGR_352_c19
import CSTR.KKGR_352_c20
import CSTR.KKGR_352_c21
import CSTR.KKGR_352_c22
import CSTR.KKGR_352_c23
import CSTR.KKGR_352_c24
import CSTR.KKGR_352_c25
import CSTR.KKGR_352_c26
import CSTR.KKGR_352_c27
import CSTR.KKGR_352_c28
import CSTR.KKGR_352_c29
import CSTR.KKGR_352_c30
import CSTR.KKGR_352_c31
import CSTR.KKGR_352_c32
import CSTR.KKGR_352_c33
import CSTR.KKGR_352_c34
import CSTR.KKGR_352_c35
import CSTR.KKGR_352_c36
import CSTR.KKGR_352_c37
import CSTR.KKGR_352_c38
import CSTR.KKGR_352_c39
import CSTR.KKGR_352_c40
import CSTR.KKGR_352_c41
import CSTR.KKGR_352_c42
import CSTR.KKGR_352_c43
import CSTR.KKGR_352_c44
import CSTR.KKGR_352_c45
import CSTR.KKGR_352_c46
import CSTR.KKGR_352_c47
import CSTR.KKGR_352_c48
import CSTR.KKGR_352_c49
import CSTR.KKGR_352_c50
import CSTR.KKGR_352_c51
import CSTR.KKGR_352_c52
import CSTR.KKGR_352_c53
import CSTR.KKGR_352_c54
import CSTR.KKGR_352_c55
import CSTR.KKGR_352_c56
import CSTR.KKGR_352_c57
import CSTR.KKGR_352_c58
import CSTR.KKGR_352_c59
import CSTR.KKGR_352_c60
import CSTR.KKGR_352_c61
import CSTR.KKGR_352_c62
import CSTR.KKGR_352_c63
import CSTR.KKGR_352_c64
import CSTR.KKGR_352_c65
import CSTR.KKGR_352_c66
import CSTR.KKGR_352_c67
import CSTR.KKGR_352_c68
import CSTR.KKGR_352_c69
import CSTR.KKGR_352_c70
import CSTR.KKGR_352_c71
import CSTR.KKGR_352_c72
import CSTR.KKGR_352_c73
import CSTR.KKGR_352_c74
import CSTR.KKGR_352_c75
import CSTR.KKGR_352_c76
import CSTR.KKGR_352_c77
import CSTR.KKGR_352_c78
import CSTR.KKGR_352_c79
import CSTR.KKGR_352_c80
import CSTR.KKGR_352_c81
import CSTR.KKGR_352_c82
import CSTR.KKGR_352_c83
import CSTR.KKGR_352_c84
import CSTR.KKGR_352_c85
import CSTR.KKGR_352_c86
import CSTR.KKGR_352_c87
import CSTR.KKGR_352_c88
import CSTR.KKGR_352_c89
import CSTR.KKGR_352_c90
import CSTR.KKGR_352_c91
import CSTR.KKGR_352_c92
import CSTR.KKGR_352_c93
import CSTR.KKGR_352_c94
import CSTR.KKGR_352_c95
import CSTR.KKGR_352_c96
import CSTR.KKGR_352_c97
import CSTR.KKGR_352_c98
import CSTR.KKGR_352_c99
import CSTR.KKGR_352_c100
import CSTR.KKGR_352_c101
import CSTR.KKGR_352_c102
import CSTR.KKGR_352_c103
import CSTR.KKGR_352_c104
import CSTR.KKGR_352_c105
import CSTR.KKGR_352_c106
import CSTR.KKGR_352_c107
import CSTR.KKGR_352_c108
import CSTR.KKGR_352_c109
import CSTR.KKGR_352_c110
import CSTR.KKGR_352_c111
import CSTR.KKGR_352_c112
import CSTR.KKGR_352_c113
import CSTR.KKGR_352_c114
import CSTR.KKGR_352_c115
import CSTR.KKGR_352_c116
import CSTR.KKGR_352_c117
import CSTR.KKGR_352_c118
import CSTR.KKGR_352_c119
import CSTR.KKGR_352_c120
import CSTR.KKGR_352_c121

namespace CSTR.KKGR_352

theorem atmostone_352 (k : Fin 4 → ℝ) (u d x y : Fin 5 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![1, 1, 0, 0, 0], ![1, 0, 1, 0, 0], ![1, 0, 0, 1, 0], ![0, 1, 0, 0, 1]] : Fin 4 → Fin 5 → ℕ) ![![1, 0, 1, 0, 0], ![1, 1, 0, 0, 0], ![0, 1, 0, 0, 1], ![1, 0, 0, 1, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![1, 1, 0, 0, 0], ![1, 0, 1, 0, 0], ![1, 0, 0, 1, 0], ![0, 1, 0, 0, 1]] : Fin 4 → Fin 5 → ℕ) ![![1, 0, 1, 0, 0], ![1, 1, 0, 0, 0], ![0, 1, 0, 0, 1], ![1, 0, 0, 1, 0]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1 <;> rcases lt_trichotomy (y 2) (x 2) with h2 | h2 | h2 <;> rcases lt_trichotomy (y 3) (x 3) with h3 | h3 | h3 <;> rcases lt_trichotomy (y 4) (x 4) with h4 | h4 | h4
  · exact (case_352_cmmmmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmmmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmmmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmmzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmmzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmmzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmmpm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmmpz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmmpp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmzmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmzmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmzmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmzzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmzzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmzzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmzpm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmzpz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmzpp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmpmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmpmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmpmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmpzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmpzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmpzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmppm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmppz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmppp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzmmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzmmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzmmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzmzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzmzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzmzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzmpm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzmpz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzmpp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzzmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzzmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzzmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzzzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzzzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzzzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzzpm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzzpz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzzpp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzpmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzpmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzpmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzpzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzpzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzpzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzppm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzppz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzppp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpmmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpmmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpmmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpmzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpmzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpmzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpmpm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpmpz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpmpp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpzmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpzmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpzmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpzzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpzzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpzzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpzpm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpzpz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpzpp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmppmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmppmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmppmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmppzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmppzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmppzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpppm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpppz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpppp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmmmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmmmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmmmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmmzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmmzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmmzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmmpm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmmpz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmmpp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmzmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmzmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmzmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmzzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmzzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmzzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmzpm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmzpz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmzpp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmpmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmpmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmpmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmpzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmpzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmpzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmppm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmppz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czmppp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czzmmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czzmmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czzmmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czzmzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czzmzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czzmzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czzmpm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czzmpz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czzmpp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czzzmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czzzmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czzzmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_352_czzzzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · funext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]
  · exact (case_352_czzzzm k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2.symm h3.symm h4).elim
  · exact (case_352_czzzmp k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2.symm h3 h4).elim
  · exact (case_352_czzzmz k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2.symm h3 h4.symm).elim
  · exact (case_352_czzzmm k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2.symm h3 h4).elim
  · exact (case_352_czzmpp k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2 h3 h4).elim
  · exact (case_352_czzmpz k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2 h3 h4.symm).elim
  · exact (case_352_czzmpm k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2 h3 h4).elim
  · exact (case_352_czzmzp k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2 h3.symm h4).elim
  · exact (case_352_czzmzz k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2 h3.symm h4.symm).elim
  · exact (case_352_czzmzm k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2 h3.symm h4).elim
  · exact (case_352_czzmmp k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2 h3 h4).elim
  · exact (case_352_czzmmz k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2 h3 h4.symm).elim
  · exact (case_352_czzmmm k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2 h3 h4).elim
  · exact (case_352_czmppp k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4).elim
  · exact (case_352_czmppz k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4.symm).elim
  · exact (case_352_czmppm k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4).elim
  · exact (case_352_czmpzp k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3.symm h4).elim
  · exact (case_352_czmpzz k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3.symm h4.symm).elim
  · exact (case_352_czmpzm k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3.symm h4).elim
  · exact (case_352_czmpmp k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4).elim
  · exact (case_352_czmpmz k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4.symm).elim
  · exact (case_352_czmpmm k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4).elim
  · exact (case_352_czmzpp k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2.symm h3 h4).elim
  · exact (case_352_czmzpz k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2.symm h3 h4.symm).elim
  · exact (case_352_czmzpm k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2.symm h3 h4).elim
  · exact (case_352_czmzzp k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2.symm h3.symm h4).elim
  · exact (case_352_czmzzz k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2.symm h3.symm h4.symm).elim
  · exact (case_352_czmzzm k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2.symm h3.symm h4).elim
  · exact (case_352_czmzmp k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2.symm h3 h4).elim
  · exact (case_352_czmzmz k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2.symm h3 h4.symm).elim
  · exact (case_352_czmzmm k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2.symm h3 h4).elim
  · exact (case_352_czmmpp k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4).elim
  · exact (case_352_czmmpz k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4.symm).elim
  · exact (case_352_czmmpm k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4).elim
  · exact (case_352_czmmzp k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3.symm h4).elim
  · exact (case_352_czmmzz k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3.symm h4.symm).elim
  · exact (case_352_czmmzm k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3.symm h4).elim
  · exact (case_352_czmmmp k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4).elim
  · exact (case_352_czmmmz k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4.symm).elim
  · exact (case_352_czmmmm k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4).elim
  · exact (case_352_cmpppp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpppz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4.symm).elim
  · exact (case_352_cmpppm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_352_cmppzp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4).elim
  · exact (case_352_cmppzz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4.symm).elim
  · exact (case_352_cmppzm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4).elim
  · exact (case_352_cmppmp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_352_cmppmz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4.symm).elim
  · exact (case_352_cmppmm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpzpp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4).elim
  · exact (case_352_cmpzpz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4.symm).elim
  · exact (case_352_cmpzpm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4).elim
  · exact (case_352_cmpzzp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3.symm h4).elim
  · exact (case_352_cmpzzz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3.symm h4.symm).elim
  · exact (case_352_cmpzzm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3.symm h4).elim
  · exact (case_352_cmpzmp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4).elim
  · exact (case_352_cmpzmz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4.symm).elim
  · exact (case_352_cmpzmm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4).elim
  · exact (case_352_cmpmpp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpmpz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4.symm).elim
  · exact (case_352_cmpmpm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpmzp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4).elim
  · exact (case_352_cmpmzz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4.symm).elim
  · exact (case_352_cmpmzm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4).elim
  · exact (case_352_cmpmmp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_352_cmpmmz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4.symm).elim
  · exact (case_352_cmpmmm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_352_cmzppp k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4).elim
  · exact (case_352_cmzppz k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4.symm).elim
  · exact (case_352_cmzppm k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4).elim
  · exact (case_352_cmzpzp k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3.symm h4).elim
  · exact (case_352_cmzpzz k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3.symm h4.symm).elim
  · exact (case_352_cmzpzm k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3.symm h4).elim
  · exact (case_352_cmzpmp k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4).elim
  · exact (case_352_cmzpmz k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4.symm).elim
  · exact (case_352_cmzpmm k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4).elim
  · exact (case_352_cmzzpp k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2.symm h3 h4).elim
  · exact (case_352_cmzzpz k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2.symm h3 h4.symm).elim
  · exact (case_352_cmzzpm k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2.symm h3 h4).elim
  · exact (case_352_cmzzzp k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2.symm h3.symm h4).elim
  · exact (case_352_cmzzzz k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2.symm h3.symm h4.symm).elim
  · exact (case_352_cmzzzm k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2.symm h3.symm h4).elim
  · exact (case_352_cmzzmp k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2.symm h3 h4).elim
  · exact (case_352_cmzzmz k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2.symm h3 h4.symm).elim
  · exact (case_352_cmzzmm k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2.symm h3 h4).elim
  · exact (case_352_cmzmpp k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4).elim
  · exact (case_352_cmzmpz k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4.symm).elim
  · exact (case_352_cmzmpm k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4).elim
  · exact (case_352_cmzmzp k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3.symm h4).elim
  · exact (case_352_cmzmzz k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3.symm h4.symm).elim
  · exact (case_352_cmzmzm k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3.symm h4).elim
  · exact (case_352_cmzmmp k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4).elim
  · exact (case_352_cmzmmz k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4.symm).elim
  · exact (case_352_cmzmmm k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4).elim
  · exact (case_352_cmmppp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmppz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4.symm).elim
  · exact (case_352_cmmppm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmpzp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4).elim
  · exact (case_352_cmmpzz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4.symm).elim
  · exact (case_352_cmmpzm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4).elim
  · exact (case_352_cmmpmp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmpmz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4.symm).elim
  · exact (case_352_cmmpmm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmzpp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4).elim
  · exact (case_352_cmmzpz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4.symm).elim
  · exact (case_352_cmmzpm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4).elim
  · exact (case_352_cmmzzp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3.symm h4).elim
  · exact (case_352_cmmzzz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3.symm h4.symm).elim
  · exact (case_352_cmmzzm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3.symm h4).elim
  · exact (case_352_cmmzmp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4).elim
  · exact (case_352_cmmzmz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4.symm).elim
  · exact (case_352_cmmzmm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4).elim
  · exact (case_352_cmmmpp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmmpz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4.symm).elim
  · exact (case_352_cmmmpm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmmzp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4).elim
  · exact (case_352_cmmmzz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4.symm).elim
  · exact (case_352_cmmmzm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4).elim
  · exact (case_352_cmmmmp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_352_cmmmmz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4.symm).elim
  · exact (case_352_cmmmmm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim

end CSTR.KKGR_352
