import sympy as sp, pickle, re, json, sys
from netlib import *
f,k,d,u=net('1148'); x,y,z=X
k0,k1,k2,k3,k4,k5=k; d0,d1,d2=d; u0,u1,u2=u
def L(e): return sp.sstr(sp.expand(e)).replace('**','^')
def sub(s,m):
    for a_,b_ in m.items(): s=re.sub(r'(?<![\w\'])'+re.escape(a_)+r'(?![\w\'])','§'+a_+'§',s)
    for a_,b_ in m.items(): s=s.replace('§'+a_+'§',b_)
    return s
A="k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2"
prm="(k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ)"
pos="(hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2)"
H="hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2"
fs=[L(g) for g in f]
def f3(i,a_,b_,c_): return sub(fs[i],{'x':a_,'y':b_,'z':c_})
xd,zd=sp.symbols('xd zd')
gr=lambda g:[sp.diff(g,v) for v in X]
G1=sp.expand(f[1]+f[2]); G2=sp.expand(f[1]-f[2])
h1=gr(G1)[0]*xd+gr(G1)[1]+gr(G1)[2]*zd; h2=gr(G2)[0]*xd+gr(G2)[1]+gr(G2)[2]*zd
Psid=gr(f[0])[0]*xd+gr(f[0])[1]+gr(f[0])[2]*zd
Dxz=sp.expand(4*k2*x*(d2+8*k5*z))
J=sp.Matrix(f).jacobian(X); det=sp.expand((-J).det())
ca=sp.expand(-d0*d2 - 8*d0*k5*z + d2*k0 - 2*d2*k1*x - 4*d2*k2*x + 8*k0*k5*z - 16*k1*k5*x*z - 32*k2*k5*x*z)
cb=sp.expand(-d0*d2 - 2*d0*k3*y + d2*k0 - 2*d2*k1*x - 4*d2*k2*x + 2*k0*k3*y - 4*k1*k3*x*y)
assert sp.expand(Psid*Dxz+2*det-ca*h1-cb*h2)==0
XT=f"(Xf {A} t)"; ZT=f"(Zf {A} t)"; m={'x':XT,'y':'t','z':ZT}
S=lambda e: sub(L(e),m)
PI="Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply"
rT="(4 * k4 * t ^ 2 + d1 * t + (u2 - u1))"
s=f"""import CSTR.HandTop
import CSTR.Hand1148Det
import CSTR.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Network 1148 (A ⇌ 2A, 2A ⇌ B + C, 2B ⇌ 2C) by reduction to one variable, with B as the parameter

`fB − fC = 0` is `4k₅C² + d₂C = 4k₄B² + d₁B + u₂ − u₁` and `fB + fC = 0` is
`2k₂A² = d₁B + d₂C + 2k₃BC − u₁ − u₂`; C and A are the positive roots. The steady states are the zeros of
`Ψ(B) = fA(A(B), B, C(B))` on the interval where both right-hand sides are positive, and on the curve
`Ψ′·4k₂A(d₂ + 8k₅C) = −2·det(−J) < 0`.
-/

open Filter Topology

namespace CSTR.Hand1148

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
    a * ((-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a)) ^ 2 + b * ((-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a)) = c := by
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = Real.sqrt (b ^ 2 + 4 * a * c) := ⟨_, rfl⟩
  rw [← hSd]
  have hS2 : S ^ 2 = b ^ 2 + 4 * a * c := by rw [hSd]; exact Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := by rw [hSd]; exact Real.sqrt_nonneg _
  have hgt : b < S := by nlinarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (-b + S) / (2 * a) := ⟨_, rfl⟩
  rw [← hs]
  have hY : s * (2 * a) = -b + S := by rw [hs]; field_simp
  refine ⟨by rw [hs]; exact div_pos (by linarith) (by positivity), ?_⟩
  have h4 : 4 * a * (a * s ^ 2 + b * s - c) = 0 := by
    linear_combination (2 * a * s + b + S) * hY + hS2
  rcases mul_eq_zero.1 h4 with h | h
  · nlinarith
  · linarith

noncomputable def r (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ := 4 * k4 * t ^ 2 + d1 * t + (u2 - u1)
noncomputable def Zf (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ :=
  (-d2 + Real.sqrt (d2 ^ 2 + 4 * (4 * k5) * r {A} t)) / (2 * (4 * k5))
noncomputable def N (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ :=
  d1 * t + d2 * Zf {A} t + 2 * k3 * t * Zf {A} t - u1 - u2
noncomputable def Xf (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ := Real.sqrt (N {A} t / (2 * k2))
noncomputable def Psi (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ := {f3(0,f'(Xf {A} t)','t',f'(Zf {A} t)')}

theorem facts {prm} {pos} (t : ℝ) (ht : 0 < t) (hr : 0 < r {A} t) (hN : 0 < N {A} t) :
    0 < {XT} ∧ 0 < {ZT} ∧ 4 * k5 * {ZT} ^ 2 + d2 * {ZT} = r {A} t ∧ 2 * k2 * {XT} ^ 2 = N {A} t := by
  obtain ⟨h1, h2⟩ := root_pos (4 * k5) d2 (r {A} t) (by positivity) hd2 hr
  have hZ : {ZT} = (-d2 + Real.sqrt (d2 ^ 2 + 4 * (4 * k5) * r {A} t)) / (2 * (4 * k5)) := rfl
  rw [← hZ] at h1 h2
  have hq : 0 < N {A} t / (2 * k2) := by positivity
  refine ⟨Real.sqrt_pos.2 hq, h1, h2, ?_⟩
  unfold Xf; rw [Real.sq_sqrt hq.le]; field_simp

theorem cont_r {prm} : Continuous (r {A}) := by unfold r; fun_prop
theorem cont_N {prm} : Continuous (N {A}) := by unfold N Zf r; fun_prop

theorem deriv_facts {prm} {pos} (t : ℝ) (ht : 0 < t) (hr : 0 < r {A} t) (hN : 0 < N {A} t) : ∃ xd zd : ℝ,
    HasDerivAt (Psi {A}) ({S(Psid)}) t ∧ {S(h1)} = 0 ∧ {S(h2)} = 0 := by
  obtain ⟨hX, hZp, -, -⟩ := facts {A} {H} t ht hr hN
  have dr : HasDerivAt (r {A}) (8 * k4 * t + d1) t := by
    have h := ((((hasDerivAt_pow 2 t).const_mul (4 * k4)).add ((hasDerivAt_id' t).const_mul d1)).add_const (u2 - u1))
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [r, {PI}]; try ring
    · push_cast; ring
  have hD : 0 < d2 ^ 2 + 4 * (4 * k5) * r {A} t := by positivity
  have dZ0 := (((dr.const_mul (4 * (4 * k5))).const_add (d2 ^ 2)).sqrt hD.ne').const_add (-d2) |>.div_const (2 * (4 * k5))
  obtain ⟨zd, hzd⟩ : ∃ zd, HasDerivAt (Zf {A}) zd t :=
    ⟨_, dZ0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [Zf])⟩
  have dN : HasDerivAt (N {A}) (d1 + d2 * zd + 2 * k3 * (t * zd + Zf {A} t)) t := by
    have h := (((((hasDerivAt_id' t).const_mul d1).add (hzd.const_mul d2)).add (((hasDerivAt_id' t).const_mul (2 * k3)).mul hzd)).sub_const u1).sub_const u2
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [N, {PI}]; try ring
    · ring
  have hq : 0 < N {A} t / (2 * k2) := by positivity
  have dX0 := (dN.div_const (2 * k2)).sqrt hq.ne'
  obtain ⟨xd, hxd⟩ : ∃ xd, HasDerivAt (Xf {A}) xd t :=
    ⟨_, dX0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [Xf])⟩
  have hnb : ∀ᶠ s in 𝓝 t, 0 < s ∧ 0 < r {A} s ∧ 0 < N {A} s :=
    (lt_mem_nhds ht).and (((cont_r {A}).continuousAt.eventually (lt_mem_nhds hr)).and
      ((cont_N {A}).continuousAt.eventually (lt_mem_nhds hN)))
  refine ⟨xd, zd, ?_, ?_, ?_⟩
  · have h := (((((((((hxd.const_mul d0).neg.add (hxd.const_mul k0)).sub ((hxd.pow 2).const_mul k1)).sub
      ((hxd.pow 2).const_mul (2 * k2))).add ((((hasDerivAt_id' t).const_mul (2 * k3)).mul hzd))).add_const u0))))
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [Psi, {PI}]; ring
    · push_cast; ring
  · -- fB + fC = 0 along the curve: 2k₂X² = N
    have hL := (hxd.pow 2).const_mul (2 * k2)
    have heq : (fun s => 2 * k2 * (Xf {A} s) ^ 2) =ᶠ[𝓝 t] N {A} := by
      filter_upwards [hnb] with s hs
      exact (facts {A} {H} s hs.1 hs.2.1 hs.2.2).2.2.2
    have := (hL.congr_of_eventuallyEq heq.symm).unique dN
    norm_num at this; linear_combination this
  · -- fB − fC = 0 along the curve: 4k₅Z² + d₂Z = r
    have hL := ((hzd.pow 2).const_mul (4 * k5)).add (hzd.const_mul d2)
    have hL' : HasDerivAt (fun s => 4 * k5 * (Zf {A} s) ^ 2 + d2 * Zf {A} s) _ t :=
      hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [{PI}])
    have heq : (fun s => 4 * k5 * (Zf {A} s) ^ 2 + d2 * Zf {A} s) =ᶠ[𝓝 t] r {A} := by
      filter_upwards [hnb] with s hs
      exact (facts {A} {H} s hs.1 hs.2.1 hs.2.2).2.2.1
    have := (hL'.congr_of_eventuallyEq heq.symm).unique dr
    norm_num at this; linear_combination this

theorem slope_neg {prm} {pos} (t : ℝ) (ht : 0 < t) (hr : 0 < r {A} t) (hN : 0 < N {A} t) (hP : Psi {A} t = 0) :
    ∃ p, HasDerivAt (Psi {A}) p t ∧ p < 0 := by
  obtain ⟨hX, hZ, hq1, hq2⟩ := facts {A} {H} t ht hr hN
  have hB : {f3(1,XT,'t',ZT)} = 0 := by
    simp only [r, N] at hq1 hq2; linear_combination (hq2 + hq1) / 2
  have hC : {f3(2,XT,'t',ZT)} = 0 := by
    simp only [r, N] at hq1 hq2; linear_combination (hq2 - hq1) / 2
  have hA0 : {f3(0,XT,'t',ZT)} = 0 := hP
  have hdet := det_pos {XT} t {ZT} {A} hX ht hZ {H} hA0 hB hC
  obtain ⟨xd, zd, hd, e1, e2⟩ := deriv_facts {A} {H} t ht hr hN
  refine ⟨_, hd, ?_⟩
  have hDp : 0 < {S(Dxz)} := by positivity
  have key : ({S(Psid)}) * ({S(Dxz)}) = -2 * ({S(det)}) := by linear_combination ({S(ca)}) * e1 + ({S(cb)}) * e2
  by_contra hcon
  push Not at hcon
  have := mul_nonneg hcon hDp.le
  linarith

end CSTR.Hand1148
"""
open('Hand1148Curve.lean','w').write(s)
pickle.dump(dict(fs=fs),open('strs1148.pkl','wb'))
# temporary det stub for testing
open('Hand1148Det_stub.lean','w').write(f"""import Mathlib.Data.Real.Basic
namespace CSTR.Hand1148
theorem det_pos (x y z : ℝ) {prm} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {pos}
    (hA : {fs[0]} = 0) (hB : {fs[1]} = 0) (hC : {fs[2]} = 0) : 0 < {L(det)} := by sorry
end CSTR.Hand1148
""")
print('ok')
