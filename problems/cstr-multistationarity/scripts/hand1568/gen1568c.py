import sympy as sp, pickle, re
C=pickle.load(open('comb1568.pkl','rb')); S=pickle.load(open('strs1568.pkl','rb')); fs=S['fs']
def L(e): return sp.sstr(sp.expand(e)).replace('**','^')
def sub(s,m):
    for a,b in m.items(): s=re.sub(r'(?<![\w\'])'+re.escape(a)+r'(?![\w\'])','§'+a+'§',s)
    for a,b in m.items(): s=s.replace('§'+a+'§',b)
    return s
A="k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2"
prm="(k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ)"
pos="(hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2)"
H="hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2"
def f3(i,a,b,c): return sub(fs[i],{'x':a,'y':b,'z':c})
PI="Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply"
YT=f"(Yr {A} t)"; ZT=f"(Zf {A} t)"
m={'x':'t','y':YT,'z':ZT}
Psid=sub(L(C['Psid']),m); Dm=sub(L(C['D']),m); det=sub(S['det'],m)
hBs=sub(L(C['hB']),m); hCs=sub(L(C['hC']),m); ca=sub(L(C['ca']),m); cb=sub(L(C['cb']),m)
Dz=lambda X,Yv: f"((d2 + k3) ^ 2 + 4 * (2 * k5) * (u2 + k2 * {X} ^ 2 + 2 * k4 * {Yv}))"
s=f"""import CSTR.HandTop
import CSTR.HandImplicit
import CSTR.Hand1568Det
import CSTR.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Network 1568 (A ⇌ 2B, 2A ⇌ C, B ⇌ 2C) by reduction to one variable

`fC = 0` gives C as the positive root `Zc(A, B)` of a quadratic. Then `F(A, B) = fB(A, B, Zc(A, B))` is
strictly decreasing in B and has exactly one positive zero `B = Yr(A)` for every `A > 0`; `Yr` has no
closed form (it solves a quartic), and its derivative comes from the implicit function theorem
(`CSTR.implicit_hasDerivAt`). The steady states are the zeros of `Ψ(A) = fA(A, Yr A, Zc(A, Yr A))`, and on
the curve `Ψ′·D = −det(−J) < 0` with `D = ∂(fB, fC)/∂(B, C) > 0`.
-/

open Filter Topology

namespace CSTR.Hand1568

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem root_eq (a b c s : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (h : a * s ^ 2 + b * s = c) :
    s = (-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a) := by
  have h1 : Real.sqrt (b ^ 2 + 4 * a * c) = 2 * a * s + b := by
    rw [show b ^ 2 + 4 * a * c = (2 * a * s + b) ^ 2 by rw [← h]; ring]
    exact Real.sqrt_sq (by positivity)
  rw [h1]; field_simp; ring

theorem root_pos (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < (-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a) ∧
    a * ((-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a)) ^ 2 + b * ((-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a)) = c ∧
    Real.sqrt (b ^ 2 + 4 * a * c) = 2 * a * ((-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a)) + b := by
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = Real.sqrt (b ^ 2 + 4 * a * c) := ⟨_, rfl⟩
  rw [← hSd]
  have hS2 : S ^ 2 = b ^ 2 + 4 * a * c := by rw [hSd]; exact Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := by rw [hSd]; exact Real.sqrt_nonneg _
  have hgt : b < S := by nlinarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (-b + S) / (2 * a) := ⟨_, rfl⟩
  rw [← hs]
  have hY : s * (2 * a) = -b + S := by rw [hs]; field_simp
  refine ⟨by rw [hs]; exact div_pos (by linarith) (by positivity), ?_, by linarith⟩
  have h4 : 4 * a * (a * s ^ 2 + b * s - c) = 0 := by
    linear_combination (2 * a * s + b + S) * hY + hS2
  rcases mul_eq_zero.1 h4 with h | h
  · nlinarith
  · linarith

noncomputable def Zc (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y : ℝ) : ℝ :=
  (-(d2 + k3) + Real.sqrt {Dz('x','y')}) / (2 * (2 * k5))
noncomputable def F (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y : ℝ) : ℝ :=
  u1 - (d1 + k4) * y + 2 * k0 * x - 2 * k1 * y ^ 2 + k5 * (Zc {A} x y) ^ 2
noncomputable def Fx (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y : ℝ) : ℝ :=
  2 * k0 + 2 * k5 * Zc {A} x y * (2 * k2 * x / Real.sqrt {Dz('x','y')})
noncomputable def Fy (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x y : ℝ) : ℝ :=
  -(d1 + k4) - 4 * k1 * y + 2 * k5 * Zc {A} x y * (2 * k4 / Real.sqrt {Dz('x','y')})
open Classical in
noncomputable def Yr (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x : ℝ) : ℝ :=
  if h : ∃ y, 0 < y ∧ F {A} x y = 0 then Classical.choose h else 1
noncomputable def Zf (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x : ℝ) : ℝ := Zc {A} x (Yr {A} x)
noncomputable def Psi (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x : ℝ) : ℝ := {f3(0,'x',f'(Yr {A} x)',f'(Zf {A} x)')}

/-- `Zc` is the positive root of `fC = 0`, and `√Dz = 4k₅·Zc + d₂ + k₃`. -/
theorem zc_facts {prm} {pos} (x y : ℝ) (hc : 0 < u2 + k2 * x ^ 2 + 2 * k4 * y) :
    0 < Zc {A} x y ∧ 2 * k5 * (Zc {A} x y) ^ 2 + (d2 + k3) * Zc {A} x y = u2 + k2 * x ^ 2 + 2 * k4 * y ∧
    Real.sqrt {Dz('x','y')} = 4 * k5 * Zc {A} x y + (d2 + k3) := by
  obtain ⟨h1, h2, h3⟩ := root_pos (2 * k5) (d2 + k3) (u2 + k2 * x ^ 2 + 2 * k4 * y) (by positivity) (by positivity) hc
  have e : Zc {A} x y = (-(d2 + k3) + Real.sqrt ((d2 + k3) ^ 2 + 4 * (2 * k5) * (u2 + k2 * x ^ 2 + 2 * k4 * y))) / (2 * (2 * k5)) := rfl
  rw [← e] at h1 h2 h3
  exact ⟨h1, h2, by linear_combination h3⟩

/-- Two positive zeros of `F x ·` cannot satisfy `y₁ < y₂`. -/
theorem F_uniq_lt {prm} {pos} (x : ℝ) (hx : 0 < x) (y1 y2 : ℝ) (h1 : 0 < y1) (h2 : 0 < y2)
    (e1 : F {A} x y1 = 0) (e2 : F {A} x y2 = 0) (h : y1 < y2) : False := by
  obtain ⟨z1p, z1e, -⟩ := zc_facts {A} {H} x y1 (by positivity)
  obtain ⟨z2p, z2e, -⟩ := zc_facts {A} {H} x y2 (by positivity)
  unfold F at e1 e2
  obtain ⟨z1, hz1⟩ : ∃ z, z = Zc {A} x y1 := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ z, z = Zc {A} x y2 := ⟨_, rfl⟩
  rw [← hz1] at z1p z1e e1
  rw [← hz2] at z2p z2e e2
  have key : (z2 - z1) * (2 * k5 * (z1 + z2) + (d2 + k3)) = 2 * k4 * (y2 - y1) := by
    linear_combination z2e - z1e
  have hf : 0 < 2 * k5 * (z1 + z2) + (d2 + k3) := by positivity
  have hdz : 0 < z2 - z1 := by
    have : 0 < (z2 - z1) * (2 * k5 * (z1 + z2) + (d2 + k3)) := by rw [key]; nlinarith
    exact pos_of_mul_pos_left this hf.le
  have hdy : 0 < y2 - y1 := by linarith
  have hsum : d1 * (y2 - y1) + 2 * k1 * (y2 - y1) * (y2 + y1) + (d2 + k3) * (z2 - z1) / 2 = 0 := by
    linear_combination e1 - e2 + (z2e - z1e) / 2
  nlinarith [mul_pos hd1 hdy, mul_pos (mul_pos hk1 hdy) (add_pos h1 h2), mul_pos (add_pos hd2 hk3) hdz]

theorem F_uniq {prm} {pos} (x : ℝ) (hx : 0 < x) (y1 y2 : ℝ) (h1 : 0 < y1) (h2 : 0 < y2)
    (e1 : F {A} x y1 = 0) (e2 : F {A} x y2 = 0) : y1 = y2 := by
  rcases lt_trichotomy y1 y2 with h | h | h
  · exact (F_uniq_lt {A} {H} x hx y1 y2 h1 h2 e1 e2 h).elim
  · exact h
  · exact (F_uniq_lt {A} {H} x hx y2 y1 h2 h1 e2 e1 h).elim

theorem F_cont {prm} {pos} (x : ℝ) : Continuous (F {A} x) := by
  unfold F Zc; fun_prop

/-- Every `x > 0` has a positive zero of `F x ·`. -/
theorem F_exists {prm} {pos} (x : ℝ) (hx : 0 < x) : ∃ y, 0 < y ∧ F {A} x y = 0 := by
  set Cx := u1 + 2 * k0 * x + u2 / 2 + k2 * x ^ 2 / 2 with hCx
  set M := Cx / (2 * k1) + 1 with hM
  have hCpos : 0 < Cx := by positivity
  have hMpos : 1 ≤ M := by have : 0 < Cx / (2 * k1) := by positivity
                           linarith
  have h0 : 0 < F {A} x 0 := by
    unfold F; have := (zc_facts {A} {H} x 0 (by positivity)).1; nlinarith [sq_nonneg (Zc {A} x 0)]
  have hMneg : F {A} x M < 0 := by
    obtain ⟨zp, ze, -⟩ := zc_facts {A} {H} x M (by positivity)
    unfold F
    have h2 : 2 * k1 * M ^ 2 > Cx := by
      have : 2 * k1 * M ≥ Cx + 2 * k1 := by rw [hM]; field_simp; ring_nf; linarith
      nlinarith
    nlinarith [mul_pos hk1 (show (0:ℝ) < M by linarith)]
  obtain ⟨y, hy, hFy⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ M by linarith) (F_cont {A} {H} x).continuousOn
    (show (0:ℝ) ∈ Set.Icc (F {A} x M) (F {A} x 0) from ⟨hMneg.le, h0.le⟩)
  refine ⟨y, lt_of_le_of_ne hy.1 ?_, hFy⟩
  rintro rfl; linarith

theorem Yr_facts {prm} {pos} (x : ℝ) (hx : 0 < x) : 0 < Yr {A} x ∧ F {A} x (Yr {A} x) = 0 := by
  have h := F_exists {A} {H} x hx
  unfold Yr; rw [dif_pos h]; exact Classical.choose_spec h

end CSTR.Hand1568
"""
open('Hand1568Curve.lean','w').write(s)
pickle.dump(dict(Psid=Psid,Dm=Dm,det=det,hBs=hBs,hCs=hCs,ca=ca,cb=cb),open('lean1568strs.pkl','wb'))
