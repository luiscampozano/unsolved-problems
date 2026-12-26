import CSTR3.MidE
import CSTR3.ConeChk

/-!
# The midpoint criterion: forms

Units: the midpoint of the two states is `(1,1,1)`, the states are `1 ± w`.  With reactants of at most two molecules the Jacobian matrix is
affine: `J(1 ± w) = Jr ± Nr`.  `Ar = Jr w` is `d_i w_i`, and `S` is the part of second order of the determinants.  `Adm` collects what two states
with negative determinants satisfy.
-/

namespace CSTR3.Mid

open KB (cn dz rs D3) 
open Finset

section
variable (rl : List ℕ) (k w : ℕ → ℝ)

/-- `∂f_i/∂x_j` at the midpoint. -/
def Jr (i j : ℕ) : ℝ := ∑ r ∈ range 4, (((cn (rs rl r).1 j : ℤ) * dz (rs rl r) i : ℤ) : ℝ) * k r
/-- Its variation along `w`. -/
def Nr (i j : ℕ) : ℝ := ∑ r ∈ range 4, (dz (rs rl r) i : ℝ) * k r *
  ∑ l ∈ range 3, (((cn (rs rl r).1 j : ℤ) * ((cn (rs rl r).1 l : ℤ) - if j = l then 1 else 0) : ℤ) : ℝ) * w l
def Fr (i : ℕ) : ℝ := ∑ r ∈ range 4, (dz (rs rl r) i : ℝ) * k r
def Ar (i : ℕ) : ℝ := ∑ j ∈ range 3, Jr rl k i j * w j
def Qr (i : ℕ) : ℝ := ∑ j ∈ range 3, Nr rl k w i j * w j
/-- Rows of the two matrices, multiplied by `w_i`. -/
def PP (p i j : ℕ) : ℝ := if p = 0 then w i * Jr rl k i j - (if i = j then Ar rl k w i else 0) else w i * Nr rl k w i j
def Sr : ℝ := D3 (PP rl k w) 0 1 1 + D3 (PP rl k w) 1 0 1 + D3 (PP rl k w) 1 1 0
def cr : ℝ := D3 (PP rl k w) 1 0 0 + D3 (PP rl k w) 0 1 0 + D3 (PP rl k w) 0 0 1
def gr : ℝ := D3 (PP rl k w) 1 1 1
end

/-! ## Scaling -/

lemma Jr_sc (rl : List ℕ) (k : ℕ → ℝ) (c : ℝ) (i j : ℕ) : Jr rl (fun r => c * k r) i j = c * Jr rl k i j := by
  simp only [Jr, mul_sum]; exact sum_congr rfl fun _ _ => by ring
lemma Fr_sc (rl : List ℕ) (k : ℕ → ℝ) (c : ℝ) (i : ℕ) : Fr rl (fun r => c * k r) i = c * Fr rl k i := by
  simp only [Fr, mul_sum]; exact sum_congr rfl fun _ _ => by ring
lemma Nr_sc (rl : List ℕ) (k w : ℕ → ℝ) (c s : ℝ) (i j : ℕ) : Nr rl (fun r => c * k r) (fun i => s * w i) i j = c * s * Nr rl k w i j := by
  simp only [Nr, mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma Ar_sc (rl : List ℕ) (k w : ℕ → ℝ) (c s : ℝ) (i : ℕ) : Ar rl (fun r => c * k r) (fun i => s * w i) i = c * s * Ar rl k w i := by
  simp only [Ar, Jr_sc, mul_sum]; exact sum_congr rfl fun _ _ => by ring
lemma Qr_sc (rl : List ℕ) (k w : ℕ → ℝ) (c s : ℝ) (i : ℕ) : Qr rl (fun r => c * k r) (fun i => s * w i) i = c * s ^ 2 * Qr rl k w i := by
  simp only [Qr, Nr_sc, mul_sum]; exact sum_congr rfl fun _ _ => by ring
lemma PP_sc (rl : List ℕ) (k w : ℕ → ℝ) (c s : ℝ) (p i j : ℕ) :
    PP rl (fun r => c * k r) (fun i => s * w i) p i j = (if p = 0 then c * s else c * s ^ 2) * PP rl k w p i j := by
  simp only [PP, Jr_sc, Nr_sc, Ar_sc]; split_ifs <;> ring
lemma D3_sc {N N' : ℕ → ℕ → ℕ → ℝ} {α : ℕ → ℝ} (h : ∀ p i j, N' p i j = α p * N p i j) (p q s : ℕ) : D3 N' p q s = α p * α q * α s * D3 N p q s := by
  simp only [D3, h]; ring
lemma Sr_sc (rl : List ℕ) (k w : ℕ → ℝ) (c s : ℝ) : Sr rl (fun r => c * k r) (fun i => s * w i) = c ^ 3 * s ^ 5 * Sr rl k w := by
  simp only [Sr, D3_sc (PP_sc rl k w c s)]; simp only [if_pos, one_ne_zero, if_false]; ring
lemma cr_sc (rl : List ℕ) (k w : ℕ → ℝ) (c s : ℝ) : cr rl (fun r => c * k r) (fun i => s * w i) = c ^ 3 * s ^ 4 * cr rl k w := by
  simp only [cr, D3_sc (PP_sc rl k w c s)]; simp only [if_pos, one_ne_zero, if_false]; ring
lemma gr_sc (rl : List ℕ) (k w : ℕ → ℝ) (c s : ℝ) : gr rl (fun r => c * k r) (fun i => s * w i) = c ^ 3 * s ^ 6 * gr rl k w := by
  simp only [gr, D3_sc (PP_sc rl k w c s)]; simp only [one_ne_zero, if_false]; ring

/-! ## The admissible set -/

/-- `W` are the absolute values of `w`, and `sg` their signs. -/
structure Adm (rl : List ℕ) (sg : ℕ → ℤ) (k W : ℕ → ℝ) : Prop where
  k0 : ∀ r < 4, 0 < k r
  W0 : ∀ i < 3, 0 < W i
  W1 : ∀ i < 3, W i < 1
  A0 : ∀ i < 3, 0 < (sg i : ℝ) * Ar rl k (fun i => sg i * W i) i
  U0 : ∀ i < 3, 0 < (sg i : ℝ) * (2 * Ar rl k (fun i => sg i * W i) i -
    sg i * W i * (2 * Fr rl k i + Qr rl k (fun i => sg i * W i) i))
  S0 : (sg 0 * sg 1 * sg 2 : ℝ) * Sr rl k (fun i => sg i * W i) < 0
  Sp : ∀ m < 3, (sg 0 * sg 1 * sg 2 : ℝ) * (Sr rl k (fun i => sg i * W i) + W m * (cr rl k (fun i => sg i * W i) + gr rl k (fun i => sg i * W i))) < 0
  Sm : ∀ m < 3, (sg 0 * sg 1 * sg 2 : ℝ) * (Sr rl k (fun i => sg i * W i) - W m * (cr rl k (fun i => sg i * W i) + gr rl k (fun i => sg i * W i))) < 0

/-! ## The same, as expressions -/

abbrev Vt := Cx × Cx × Cx
def vr (V : Vt) (h : ℕ) : Cx := match h with | 0 => V.1 | 1 => V.2.1 | _ => V.2.2

/-- What the expressions depend on: reactions, signs, generators of the cell, the largest species, and `a < L W_m^2 < b`; signs of `Qr`; and
whether the two weights are used. -/
structure Dat where
  rl : List ℕ
  sg : ℕ → ℤ
  V : Vt
  m : ℕ
  a : ℕ
  b : ℕ
  L : ℕ
  q : ℕ → ℤ
  two : Bool

section
variable (D : Dat)

def eaw (i : ℕ) : E := .add (.c (cn (vr D.V 0) i)) (.add (.mul (.c (cn (vr D.V 1) i)) (.v 0)) (.mul (.c (cn (vr D.V 2) i)) (.v 1)))
def l1 : List E := [eaw D 0, eaw D 1, eaw D 2, .mul (.c (D.sg 0)) (eaw D 0), .mul (.c (D.sg 1)) (eaw D 1), .mul (.c (D.sg 2)) (eaw D 2),
  .c 1, .v 3, .v 4, .v 5, .mul (.mul (.add (.c 1) (.v 2)) (.c D.L)) (.mul (eaw D D.m) (eaw D D.m)), .add (.c D.a) (.mul (.c D.b) (.v 2))]
def eJ (i j : ℕ) : E := .s 4 fun r => .mul (.c ((cn (rs D.rl r).1 j : ℤ) * dz (rs D.rl r) i)) (.v (6 + r))
def eN (i j : ℕ) : E := .s 4 fun r => .mul (.mul (.c (dz (rs D.rl r) i)) (.v (6 + r)))
  (.s 3 fun l => .mul (.c ((cn (rs D.rl r).1 j : ℤ) * ((cn (rs D.rl r).1 l : ℤ) - if j = l then 1 else 0))) (.v (3 + l)))
def eF (i : ℕ) : E := .s 4 fun r => .mul (.c (dz (rs D.rl r) i)) (.v (6 + r))
def l2 : List E := [.v 0, .v 1, .v 2, .v 3, .v 4, .v 5, .v 6, .v 7, .v 8, .v 9, .v 10, .v 11,
  eJ D 0 0, eJ D 0 1, eJ D 0 2, eJ D 1 0, eJ D 1 1, eJ D 1 2, eJ D 2 0, eJ D 2 1, eJ D 2 2,
  eN D 0 0, eN D 0 1, eN D 0 2, eN D 1 0, eN D 1 1, eN D 1 2, eN D 2 0, eN D 2 1, eN D 2 2, eF D 0, eF D 1, eF D 2]
def eA (i : ℕ) : E := .s 3 fun j => .mul (.v (12 + 3 * i + j)) (.v (3 + j))
def eQ (i : ℕ) : E := .s 3 fun j => .mul (.v (21 + 3 * i + j)) (.v (3 + j))
def eP (i j : ℕ) : E := .add (.mul (.v (3 + i)) (.v (12 + 3 * i + j))) (if i = j then .mul (.c (-1)) (eA i) else .c 0)
def eG (i j : ℕ) : E := .mul (.v (3 + i)) (.v (21 + 3 * i + j))
def l3 : List E := [.v 0, .v 1, .v 2, .v 3, .v 4, .v 5, .v 6, .v 7, .v 8, .v 9, .v 10, .v 11, eA 0, eA 1, eA 2, eQ 0, eQ 1, eQ 2, .v 30, .v 31, .v 32,
  eP 0 0, eP 0 1, eP 0 2, eP 1 0, eP 1 1, eP 1 2, eP 2 0, eP 2 1, eP 2 2, eG 0 0, eG 0 1, eG 0 2, eG 1 0, eG 1 1, eG 1 2, eG 2 0, eG 2 1, eG 2 2]
def eM (p i j : ℕ) : E := .v (21 + 9 * p + 3 * i + j)
def eS : E := .add (.add (.d3 eM 0 1 1) (.d3 eM 1 0 1)) (.d3 eM 1 1 0)
def eR : E := .add (.mul (.v 10) (.add (.add (.d3 eM 1 0 0) (.d3 eM 0 1 0)) (.d3 eM 0 0 1))) (.mul (.v 11) (.d3 eM 1 1 1))
def eU (i : ℕ) : E := .mul (.c (D.sg i)) (.add (.mul (.c 2) (.mul (.v 10) (.v (12 + i))))
  (.mul (.c (-1)) (.mul (.v (3 + i)) (.add (.mul (.c 2) (.mul (.v 10) (.v (18 + i)))) (.mul (.v 11) (.v (15 + i)))))))
def esg : ℤ := D.sg 0 * D.sg 1 * D.sg 2
def l4 : List E := [.v 6, .v 7, .v 8, .v 9, .mul (.c (D.sg 0)) (.v 12), .mul (.c (D.sg 1)) (.v 13), .mul (.c (D.sg 2)) (.v 14), eU D 0, eU D 1, eU D 2,
  .mul (.c (D.q 0)) (.v 15), .mul (.c (D.q 1)) (.v 16), .mul (.c (D.q 2)) (.v 17),
  bif D.two then .mul (.c (esg D)) (.add (.mul (.v 10) eS) (.mul (.v D.m) eR)) else .mul (.c (esg D)) eS,
  bif D.two then .mul (.c (esg D)) (.add (.mul (.v 10) eS) (.mul (.c (-1)) (.mul (.v D.m) eR))) else .c 0]

variable (x : ℕ → ℝ)
/-- Real values of the four tables. -/
def r1 : ℕ → ℝ := rtab x (l1 D)
def r2 : ℕ → ℝ := rtab (r1 D x) (l2 D)
def r3 : ℕ → ℝ := rtab (r2 D x) l3
def r4 : ℕ → ℝ := rtab (r3 D x) (l4 D)

def xW (i : ℕ) : ℝ := cn (vr D.V 0) i + (cn (vr D.V 1) i * x 0 + cn (vr D.V 2) i * x 1)
def xk (r : ℕ) : ℝ := if r = 0 then 1 else x (r + 2)
def xw (i : ℕ) : ℝ := D.sg i * xW D x i
def xd : ℝ := (1 + x 2) * D.L * (xW D x D.m * xW D x D.m)
def xn : ℝ := D.a + D.b * x 2

lemma r1_w (i : ℕ) (hi : i < 3) : r1 D x (3 + i) = xw D x i := by
  interval_cases i <;> simp [r1, rtab, l1, E.ev, eaw, xw, xW]
lemma r1_W (i : ℕ) (hi : i < 3) : r1 D x i = xW D x i := by
  interval_cases i <;> simp [r1, rtab, l1, E.ev, eaw, xW]
lemma r1_k (i : ℕ) (hi : i < 4) : r1 D x (6 + i) = xk x i := by
  interval_cases i <;> simp [r1, rtab, l1, E.ev, xk]
lemma r1_d : r1 D x 10 = xd D x := by simp [r1, rtab, l1, E.ev, eaw, xd, xW]
lemma r1_n : r1 D x 11 = xn D x := by simp [r1, rtab, l1, E.ev, xn]

lemma ev_J (i j : ℕ) : (eJ D i j).ev (r1 D x) = Jr D.rl (xk x) i j := by
  simp only [eJ, ev_s, Jr, E.ev]
  exact sum_congr rfl fun r hr => by rw [r1_k D x r (mem_range.1 hr)]
lemma ev_N (i j : ℕ) : (eN D i j).ev (r1 D x) = Nr D.rl (xk x) (xw D x) i j := by
  simp only [eN, ev_s, Nr, E.ev]
  exact sum_congr rfl fun r hr => by
    rw [r1_k D x r (mem_range.1 hr)]
    exact congrArg _ (sum_congr rfl fun l hl => by rw [r1_w D x l (mem_range.1 hl)])
lemma ev_F (i : ℕ) : (eF D i).ev (r1 D x) = Fr D.rl (xk x) i := by
  simp only [eF, ev_s, Fr, E.ev]
  exact sum_congr rfl fun r hr => by rw [r1_k D x r (mem_range.1 hr)]

lemma r2_lo (i : ℕ) (hi : i < 12) : r2 D x i = r1 D x i := by interval_cases i <;> rfl
lemma r2_J (i j : ℕ) (hi : i < 3) (hj : j < 3) : r2 D x (12 + 3 * i + j) = Jr D.rl (xk x) i j := by
  rw [← ev_J D]; interval_cases i <;> interval_cases j <;> rfl
lemma r2_N (i j : ℕ) (hi : i < 3) (hj : j < 3) : r2 D x (21 + 3 * i + j) = Nr D.rl (xk x) (xw D x) i j := by
  rw [← ev_N D]; interval_cases i <;> interval_cases j <;> rfl
lemma r2_F (i : ℕ) (hi : i < 3) : r2 D x (30 + i) = Fr D.rl (xk x) i := by
  rw [← ev_F D]; interval_cases i <;> rfl
lemma r2_w (i : ℕ) (hi : i < 3) : r2 D x (3 + i) = xw D x i := by rw [r2_lo D x _ (by omega), r1_w D x i hi]

lemma ev_A (i : ℕ) (hi : i < 3) : (eA i).ev (r2 D x) = Ar D.rl (xk x) (xw D x) i := by
  simp only [eA, ev_s, Ar, E.ev]
  exact sum_congr rfl fun j hj => by rw [r2_J D x i j hi (mem_range.1 hj), r2_w D x j (mem_range.1 hj)]
lemma ev_Q (i : ℕ) (hi : i < 3) : (eQ i).ev (r2 D x) = Qr D.rl (xk x) (xw D x) i := by
  simp only [eQ, ev_s, Qr, E.ev]
  exact sum_congr rfl fun j hj => by rw [r2_N D x i j hi (mem_range.1 hj), r2_w D x j (mem_range.1 hj)]
lemma ev_P (i j : ℕ) (hi : i < 3) (hj : j < 3) : (eP i j).ev (r2 D x) = PP D.rl (xk x) (xw D x) 0 i j := by
  simp only [eP, E.ev, PP, if_true, r2_J D x i j hi hj, r2_w D x i hi]
  by_cases h : i = j
  · simp only [if_pos h, E.ev, ev_A D x i hi]; push_cast; ring
  · simp only [if_neg h, E.ev]; push_cast; ring
lemma ev_G (i j : ℕ) (hi : i < 3) (hj : j < 3) : (eG i j).ev (r2 D x) = PP D.rl (xk x) (xw D x) 1 i j := by
  simp only [eG, E.ev, PP, one_ne_zero, if_false, r2_N D x i j hi hj, r2_w D x i hi]

lemma r3_lo (i : ℕ) (hi : i < 12) : r3 D x i = r1 D x i := by rw [← r2_lo D x i hi]; interval_cases i <;> rfl
lemma r3_A (i : ℕ) (hi : i < 3) : r3 D x (12 + i) = Ar D.rl (xk x) (xw D x) i := by rw [← ev_A D x i hi]; interval_cases i <;> rfl
lemma r3_Q (i : ℕ) (hi : i < 3) : r3 D x (15 + i) = Qr D.rl (xk x) (xw D x) i := by rw [← ev_Q D x i hi]; interval_cases i <;> rfl
lemma r3_F (i : ℕ) (hi : i < 3) : r3 D x (18 + i) = Fr D.rl (xk x) i := by rw [← r2_F D x i hi]; interval_cases i <;> rfl
lemma r3_M (p i j : ℕ) (hp : p < 2) (hi : i < 3) (hj : j < 3) : r3 D x (21 + 9 * p + 3 * i + j) = PP D.rl (xk x) (xw D x) p i j := by
  interval_cases p
  · rw [← ev_P D x i j hi hj]; interval_cases i <;> interval_cases j <;> rfl
  · rw [← ev_G D x i j hi hj]; interval_cases i <;> interval_cases j <;> rfl

lemma ev_D (p q s : ℕ) (hp : p < 2) (hq : q < 2) (hs : s < 2) : (E.d3 eM p q s).ev (r3 D x) = D3 (PP D.rl (xk x) (xw D x)) p q s := by
  rw [ev_d3]
  simp only [D3, eM, E.ev, r3_M D x _ _ _ hp, r3_M D x _ _ _ hq, r3_M D x _ _ _ hs, show (0 : ℕ) < 3 by omega, show (1 : ℕ) < 3 by omega, show (2 : ℕ) < 3 by omega]
lemma ev_S : eS.ev (r3 D x) = Sr D.rl (xk x) (xw D x) := by
  simp only [eS, E.ev, Sr, ev_D D x _ _ _ (show (0 : ℕ) < 2 by omega), ev_D D x _ _ _ (show (1 : ℕ) < 2 by omega), show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega]
lemma ev_R : eR.ev (r3 D x) = xd D x * cr D.rl (xk x) (xw D x) + xn D x * gr D.rl (xk x) (xw D x) := by
  simp only [eR, E.ev, cr, gr, ev_D D x _ _ _ (show (0 : ℕ) < 2 by omega), ev_D D x _ _ _ (show (1 : ℕ) < 2 by omega), show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega,
    r3_lo D x 10 (by omega), r3_lo D x 11 (by omega), r1_d, r1_n]

lemma r4_k (i : ℕ) (hi : i < 4) : r4 D x i = xk x i := by
  rw [← r1_k D x i hi, ← r3_lo D x _ (by omega)]; interval_cases i <;> rfl
lemma r4_A (i : ℕ) (hi : i < 3) : r4 D x (4 + i) = D.sg i * Ar D.rl (xk x) (xw D x) i := by
  rw [← r3_A D x i hi]; interval_cases i <;> rfl
lemma r4_U (i : ℕ) (hi : i < 3) : r4 D x (7 + i) = D.sg i * (2 * (xd D x * Ar D.rl (xk x) (xw D x) i) -
    xw D x i * (2 * (xd D x * Fr D.rl (xk x) i) + xn D x * Qr D.rl (xk x) (xw D x) i)) := by
  have : r4 D x (7 + i) = (eU D i).ev (r3 D x) := by interval_cases i <;> rfl
  rw [this]
  simp only [eU, E.ev, r3_A D x i hi, r3_Q D x i hi, r3_F D x i hi, r3_lo D x 10 (by omega), r3_lo D x 11 (by omega), r3_lo D x (3 + i) (by omega), r1_d, r1_n, r1_w D x i hi]
  push_cast; ring
lemma r4_Q (i : ℕ) (hi : i < 3) : r4 D x (10 + i) = D.q i * Qr D.rl (xk x) (xw D x) i := by
  rw [← r3_Q D x i hi]; interval_cases i <;> rfl
lemma r4_S (h : D.two = false) : r4 D x 13 = esg D * Sr D.rl (xk x) (xw D x) ∧ r4 D x 14 = 0 := by
  constructor
  · rw [← ev_S]; simp [r4, rtab, l4, h, E.ev]
  · simp [r4, rtab, l4, h, E.ev]
lemma r4_T (h : D.two = true) (hm : D.m < 3) :
    r4 D x 13 = esg D * (xd D x * Sr D.rl (xk x) (xw D x) + xW D x D.m * (xd D x * cr D.rl (xk x) (xw D x) + xn D x * gr D.rl (xk x) (xw D x))) ∧
    r4 D x 14 = esg D * (xd D x * Sr D.rl (xk x) (xw D x) - xW D x D.m * (xd D x * cr D.rl (xk x) (xw D x) + xn D x * gr D.rl (xk x) (xw D x))) := by
  have e1 := r3_lo D x D.m (by omega)
  rw [r1_W D x _ hm] at e1
  rw [← ev_S, ← ev_R, ← e1, ← r1_d, ← r3_lo D x 10 (by omega)]
  constructor
  · simp [r4, rtab, l4, h, E.ev]
  · simp [r4, rtab, l4, h, E.ev]; ring_nf; simp
end

end CSTR3.Mid
