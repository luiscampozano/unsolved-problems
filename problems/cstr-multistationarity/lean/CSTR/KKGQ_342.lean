import CSTR.KKGQ_342_c1
import CSTR.KKGQ_342_c2
import CSTR.KKGQ_342_c3
import CSTR.KKGQ_342_c4
import CSTR.KKGQ_342_c5
import CSTR.KKGQ_342_c6
import CSTR.KKGQ_342_c7
import CSTR.KKGQ_342_c8
import CSTR.KKGQ_342_c9
import CSTR.KKGQ_342_c10
import CSTR.KKGQ_342_c11
import CSTR.KKGQ_342_c12
import CSTR.KKGQ_342_c13
import CSTR.KKGQ_342_c14
import CSTR.KKGQ_342_c15
import CSTR.KKGQ_342_c16
import CSTR.KKGQ_342_c17
import CSTR.KKGQ_342_c18
import CSTR.KKGQ_342_c19
import CSTR.KKGQ_342_c20
import CSTR.KKGQ_342_c21
import CSTR.KKGQ_342_c22
import CSTR.KKGQ_342_c23
import CSTR.KKGQ_342_c24
import CSTR.KKGQ_342_c25
import CSTR.KKGQ_342_c26
import CSTR.KKGQ_342_c27
import CSTR.KKGQ_342_c28
import CSTR.KKGQ_342_c29
import CSTR.KKGQ_342_c30
import CSTR.KKGQ_342_c31
import CSTR.KKGQ_342_c32
import CSTR.KKGQ_342_c33
import CSTR.KKGQ_342_c34
import CSTR.KKGQ_342_c35
import CSTR.KKGQ_342_c36
import CSTR.KKGQ_342_c37
import CSTR.KKGQ_342_c38
import CSTR.KKGQ_342_c39
import CSTR.KKGQ_342_c40
import CSTR.KKGQ_342_c41
import CSTR.KKGQ_342_c42
import CSTR.KKGQ_342_c43
import CSTR.KKGQ_342_c44
import CSTR.KKGQ_342_c45
import CSTR.KKGQ_342_c46
import CSTR.KKGQ_342_c47
import CSTR.KKGQ_342_c48
import CSTR.KKGQ_342_c49
import CSTR.KKGQ_342_c50
import CSTR.KKGQ_342_c51
import CSTR.KKGQ_342_c52
import CSTR.KKGQ_342_c53
import CSTR.KKGQ_342_c54
import CSTR.KKGQ_342_c55
import CSTR.KKGQ_342_c56
import CSTR.KKGQ_342_c57
import CSTR.KKGQ_342_c58
import CSTR.KKGQ_342_c59
import CSTR.KKGQ_342_c60
import CSTR.KKGQ_342_c61
import CSTR.KKGQ_342_c62
import CSTR.KKGQ_342_c63
import CSTR.KKGQ_342_c64
import CSTR.KKGQ_342_c65
import CSTR.KKGQ_342_c66
import CSTR.KKGQ_342_c67
import CSTR.KKGQ_342_c68
import CSTR.KKGQ_342_c69
import CSTR.KKGQ_342_c70
import CSTR.KKGQ_342_c71
import CSTR.KKGQ_342_c72
import CSTR.KKGQ_342_c73
import CSTR.KKGQ_342_c74
import CSTR.KKGQ_342_c75
import CSTR.KKGQ_342_c76
import CSTR.KKGQ_342_c77
import CSTR.KKGQ_342_c78
import CSTR.KKGQ_342_c79
import CSTR.KKGQ_342_c80
import CSTR.KKGQ_342_c81
import CSTR.KKGQ_342_c82
import CSTR.KKGQ_342_c83
import CSTR.KKGQ_342_c84
import CSTR.KKGQ_342_c85
import CSTR.KKGQ_342_c86
import CSTR.KKGQ_342_c87
import CSTR.KKGQ_342_c88
import CSTR.KKGQ_342_c89
import CSTR.KKGQ_342_c90
import CSTR.KKGQ_342_c91
import CSTR.KKGQ_342_c92
import CSTR.KKGQ_342_c93
import CSTR.KKGQ_342_c94
import CSTR.KKGQ_342_c95
import CSTR.KKGQ_342_c96
import CSTR.KKGQ_342_c97
import CSTR.KKGQ_342_c98
import CSTR.KKGQ_342_c99
import CSTR.KKGQ_342_c100
import CSTR.KKGQ_342_c101
import CSTR.KKGQ_342_c102
import CSTR.KKGQ_342_c103
import CSTR.KKGQ_342_c104
import CSTR.KKGQ_342_c105
import CSTR.KKGQ_342_c106
import CSTR.KKGQ_342_c107
import CSTR.KKGQ_342_c108
import CSTR.KKGQ_342_c109
import CSTR.KKGQ_342_c110
import CSTR.KKGQ_342_c111
import CSTR.KKGQ_342_c112
import CSTR.KKGQ_342_c113
import CSTR.KKGQ_342_c114
import CSTR.KKGQ_342_c115
import CSTR.KKGQ_342_c116
import CSTR.KKGQ_342_c117
import CSTR.KKGQ_342_c118
import CSTR.KKGQ_342_c119
import CSTR.KKGQ_342_c120
import CSTR.KKGQ_342_c121

namespace CSTR.KKGQ_342

theorem atmostone_342 (k : Fin 4 → ℝ) (u d x y : Fin 5 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0], ![0, 1, 1, 0, 0], ![1, 0, 0, 1, 0], ![0, 1, 0, 0, 1]] : Fin 4 → Fin 5 → ℕ) ![![0, 1, 1, 0, 0], ![2, 0, 0, 0, 0], ![0, 1, 0, 0, 1], ![1, 0, 0, 1, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![2, 0, 0, 0, 0], ![0, 1, 1, 0, 0], ![1, 0, 0, 1, 0], ![0, 1, 0, 0, 1]] : Fin 4 → Fin 5 → ℕ) ![![0, 1, 1, 0, 0], ![2, 0, 0, 0, 0], ![0, 1, 0, 0, 1], ![1, 0, 0, 1, 0]] k u d y i = 0) : x = y := by
  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1 <;> rcases lt_trichotomy (y 2) (x 2) with h2 | h2 | h2 <;> rcases lt_trichotomy (y 3) (x 3) with h3 | h3 | h3 <;> rcases lt_trichotomy (y 4) (x 4) with h4 | h4 | h4
  · exact (case_342_cmmmmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmmmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmmmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmmzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmmzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmmzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmmpm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmmpz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmmpp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmzmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmzmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmzmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmzzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmzzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmzzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmzpm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmzpz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmzpp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmpmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmpmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmpmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmpzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmpzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmpzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmppm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmppz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmppp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzmmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzmmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzmmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzmzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzmzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzmzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzmpm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzmpz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzmpp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzzmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzzmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzzmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzzzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzzzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzzzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzzpm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzzpz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzzpp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzpmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzpmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzpmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzpzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzpzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzpzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzppm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzppz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzppp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpmmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpmmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpmmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpmzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpmzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpmzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpmpm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpmpz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpmpp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpzmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpzmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpzmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpzzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpzzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpzzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpzpm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpzpz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpzpp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmppmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmppmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmppmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmppzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmppzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmppzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpppm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpppz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpppp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmmmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmmmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmmmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmmzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmmzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmmzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmmpm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmmpz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmmpp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmzmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmzmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmzmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmzzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmzzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmzzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmzpm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmzpz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmzpp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmpmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmpmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmpmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmpzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmpzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmpzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmppm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmppz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czmppp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czzmmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czzmmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czzmmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czzmzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czzmzz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czzmzp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czzmpm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czzmpz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czzmpp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czzzmm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czzzmz k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czzzmp k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · exact (case_342_czzzzm k u d x y hk hu hd hx hy hfx hfy h0 h1 h2 h3 h4).elim
  · funext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]
  · exact (case_342_czzzzm k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2.symm h3.symm h4).elim
  · exact (case_342_czzzmp k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2.symm h3 h4).elim
  · exact (case_342_czzzmz k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2.symm h3 h4.symm).elim
  · exact (case_342_czzzmm k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2.symm h3 h4).elim
  · exact (case_342_czzmpp k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2 h3 h4).elim
  · exact (case_342_czzmpz k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2 h3 h4.symm).elim
  · exact (case_342_czzmpm k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2 h3 h4).elim
  · exact (case_342_czzmzp k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2 h3.symm h4).elim
  · exact (case_342_czzmzz k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2 h3.symm h4.symm).elim
  · exact (case_342_czzmzm k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2 h3.symm h4).elim
  · exact (case_342_czzmmp k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2 h3 h4).elim
  · exact (case_342_czzmmz k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2 h3 h4.symm).elim
  · exact (case_342_czzmmm k u d y x hk hu hd hy hx hfy hfx h0.symm h1.symm h2 h3 h4).elim
  · exact (case_342_czmppp k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4).elim
  · exact (case_342_czmppz k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4.symm).elim
  · exact (case_342_czmppm k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4).elim
  · exact (case_342_czmpzp k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3.symm h4).elim
  · exact (case_342_czmpzz k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3.symm h4.symm).elim
  · exact (case_342_czmpzm k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3.symm h4).elim
  · exact (case_342_czmpmp k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4).elim
  · exact (case_342_czmpmz k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4.symm).elim
  · exact (case_342_czmpmm k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4).elim
  · exact (case_342_czmzpp k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2.symm h3 h4).elim
  · exact (case_342_czmzpz k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2.symm h3 h4.symm).elim
  · exact (case_342_czmzpm k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2.symm h3 h4).elim
  · exact (case_342_czmzzp k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2.symm h3.symm h4).elim
  · exact (case_342_czmzzz k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2.symm h3.symm h4.symm).elim
  · exact (case_342_czmzzm k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2.symm h3.symm h4).elim
  · exact (case_342_czmzmp k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2.symm h3 h4).elim
  · exact (case_342_czmzmz k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2.symm h3 h4.symm).elim
  · exact (case_342_czmzmm k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2.symm h3 h4).elim
  · exact (case_342_czmmpp k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4).elim
  · exact (case_342_czmmpz k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4.symm).elim
  · exact (case_342_czmmpm k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4).elim
  · exact (case_342_czmmzp k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3.symm h4).elim
  · exact (case_342_czmmzz k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3.symm h4.symm).elim
  · exact (case_342_czmmzm k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3.symm h4).elim
  · exact (case_342_czmmmp k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4).elim
  · exact (case_342_czmmmz k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4.symm).elim
  · exact (case_342_czmmmm k u d y x hk hu hd hy hx hfy hfx h0.symm h1 h2 h3 h4).elim
  · exact (case_342_cmpppp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpppz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4.symm).elim
  · exact (case_342_cmpppm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_342_cmppzp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4).elim
  · exact (case_342_cmppzz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4.symm).elim
  · exact (case_342_cmppzm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4).elim
  · exact (case_342_cmppmp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_342_cmppmz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4.symm).elim
  · exact (case_342_cmppmm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpzpp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4).elim
  · exact (case_342_cmpzpz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4.symm).elim
  · exact (case_342_cmpzpm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4).elim
  · exact (case_342_cmpzzp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3.symm h4).elim
  · exact (case_342_cmpzzz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3.symm h4.symm).elim
  · exact (case_342_cmpzzm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3.symm h4).elim
  · exact (case_342_cmpzmp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4).elim
  · exact (case_342_cmpzmz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4.symm).elim
  · exact (case_342_cmpzmm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4).elim
  · exact (case_342_cmpmpp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpmpz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4.symm).elim
  · exact (case_342_cmpmpm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpmzp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4).elim
  · exact (case_342_cmpmzz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4.symm).elim
  · exact (case_342_cmpmzm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4).elim
  · exact (case_342_cmpmmp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_342_cmpmmz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4.symm).elim
  · exact (case_342_cmpmmm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_342_cmzppp k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4).elim
  · exact (case_342_cmzppz k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4.symm).elim
  · exact (case_342_cmzppm k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4).elim
  · exact (case_342_cmzpzp k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3.symm h4).elim
  · exact (case_342_cmzpzz k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3.symm h4.symm).elim
  · exact (case_342_cmzpzm k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3.symm h4).elim
  · exact (case_342_cmzpmp k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4).elim
  · exact (case_342_cmzpmz k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4.symm).elim
  · exact (case_342_cmzpmm k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4).elim
  · exact (case_342_cmzzpp k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2.symm h3 h4).elim
  · exact (case_342_cmzzpz k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2.symm h3 h4.symm).elim
  · exact (case_342_cmzzpm k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2.symm h3 h4).elim
  · exact (case_342_cmzzzp k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2.symm h3.symm h4).elim
  · exact (case_342_cmzzzz k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2.symm h3.symm h4.symm).elim
  · exact (case_342_cmzzzm k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2.symm h3.symm h4).elim
  · exact (case_342_cmzzmp k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2.symm h3 h4).elim
  · exact (case_342_cmzzmz k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2.symm h3 h4.symm).elim
  · exact (case_342_cmzzmm k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2.symm h3 h4).elim
  · exact (case_342_cmzmpp k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4).elim
  · exact (case_342_cmzmpz k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4.symm).elim
  · exact (case_342_cmzmpm k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4).elim
  · exact (case_342_cmzmzp k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3.symm h4).elim
  · exact (case_342_cmzmzz k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3.symm h4.symm).elim
  · exact (case_342_cmzmzm k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3.symm h4).elim
  · exact (case_342_cmzmmp k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4).elim
  · exact (case_342_cmzmmz k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4.symm).elim
  · exact (case_342_cmzmmm k u d y x hk hu hd hy hx hfy hfx h0 h1.symm h2 h3 h4).elim
  · exact (case_342_cmmppp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmppz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4.symm).elim
  · exact (case_342_cmmppm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmpzp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4).elim
  · exact (case_342_cmmpzz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4.symm).elim
  · exact (case_342_cmmpzm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4).elim
  · exact (case_342_cmmpmp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmpmz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4.symm).elim
  · exact (case_342_cmmpmm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmzpp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4).elim
  · exact (case_342_cmmzpz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4.symm).elim
  · exact (case_342_cmmzpm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4).elim
  · exact (case_342_cmmzzp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3.symm h4).elim
  · exact (case_342_cmmzzz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3.symm h4.symm).elim
  · exact (case_342_cmmzzm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3.symm h4).elim
  · exact (case_342_cmmzmp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4).elim
  · exact (case_342_cmmzmz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4.symm).elim
  · exact (case_342_cmmzmm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2.symm h3 h4).elim
  · exact (case_342_cmmmpp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmmpz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4.symm).elim
  · exact (case_342_cmmmpm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmmzp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4).elim
  · exact (case_342_cmmmzz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4.symm).elim
  · exact (case_342_cmmmzm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3.symm h4).elim
  · exact (case_342_cmmmmp k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim
  · exact (case_342_cmmmmz k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4.symm).elim
  · exact (case_342_cmmmmm k u d y x hk hu hd hy hx hfy hfx h0 h1 h2 h3 h4).elim

end CSTR.KKGQ_342
