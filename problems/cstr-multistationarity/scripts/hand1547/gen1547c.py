import pickle, re, json, sys
sys.path.insert(0,'/home/claude/unsolved-problems/problems/cstr-multistationarity/scripts'); import classify as Cl
S=pickle.load(open('strs1547.pkl','rb')); fs=S['fs']
A="k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2"
prm="(k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ)"
pos="(hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2)"
H="hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2"
def sub(s,m):
    for a,b in m.items(): s=re.sub(r'(?<![\w\'])'+re.escape(a)+r'(?![\w\'])','§'+a+'§',s)
    for a,b in m.items(): s=s.replace('§'+a+'§',b)
    return s
def f3(i,a,b,c): return sub(fs[i],{'x':a,'y':b,'z':c})
YT=f"(Yf {A} t)"; WT=f"(Wf {A} t)"; hAt=f"(hA {A} t)"
PI="Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply"
Psid=sub(S['Psid'],{'x':'t','Y':YT,'W':WT})
T0=sub(S['T0'],{'x':'t','Y':YT,'W':WT}); M=sub(S['M'],{'x':'t','Y':YT,'W':WT})
detT=sub(S['det'],{'x':'t','y':YT,'z':WT})
S1=f"(6 * k1 * {YT} + (d1 + 3 * k3))"; S2=f"(4 * k5 * {WT} + d2)"
s=f"""import CSTR.HandTop
import CSTR.Hand1547Det
import CSTR.Hand1547Id
import CSTR.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Network 1547 (A ⇌ 2B, 2A ⇌ B, A + B ⇌ 2C) by reduction to one variable

`fA − fB = 0` reads `3k₁B² + (d₁+3k₃)B = h(A)` with `h` increasing, and `fC = 0` reads
`2k₅C² + d₂C = u₂ + 2k₄AB`; B and C are the positive roots. The steady states are the zeros of
`Ψ(A) = fA + fC/2` with `h(A) > 0`. On the curve, `Ψ′·(6k₁B + d₁ + 3k₃)(4k₅C + d₂) = −det(−J) < 0`.
-/

namespace CSTR.Hand1547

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

/-- The positive root is positive and solves the equation. -/
theorem root_pos (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < (-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a) ∧
    a * ((-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a)) ^ 2 + b * ((-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a)) = c := by
  have hS2 : Real.sqrt (b ^ 2 + 4 * a * c) ^ 2 = b ^ 2 + 4 * a * c := Real.sq_sqrt (by positivity)
  have hS0 := Real.sqrt_nonneg (b ^ 2 + 4 * a * c)
  have hgt : b < Real.sqrt (b ^ 2 + 4 * a * c) := by nlinarith
  refine ⟨div_pos (by linarith) (by positivity), ?_⟩
  field_simp
  linear_combination (4 * a ^ 2) * hS2

noncomputable def hA (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ := 3 * k2 * t ^ 2 + (d0 + 3 * k0) * t + (u1 - u0)
noncomputable def Yf (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ :=
  (-(d1 + 3 * k3) + Real.sqrt ((d1 + 3 * k3) ^ 2 + 4 * (3 * k1) * hA {A} t)) / (2 * (3 * k1))
noncomputable def Wf (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ :=
  (-d2 + Real.sqrt (d2 ^ 2 + 4 * (2 * k5) * (u2 + 2 * k4 * t * Yf {A} t))) / (2 * (2 * k5))
noncomputable def Psi (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t : ℝ) : ℝ :=
  u0 + u2 / 2 - (d0 + k0) * t + k1 * (Yf {A} t) ^ 2 - 2 * k2 * t ^ 2 + 2 * k3 * Yf {A} t - d2 * Wf {A} t / 2

theorem facts {prm} {pos} (t : ℝ) (ht : 0 < t) (hh : 0 < {hAt}) :
    0 < {YT} ∧ 0 < {WT} ∧ 3 * k1 * {YT} ^ 2 + (d1 + 3 * k3) * {YT} = {hAt} ∧
    2 * k5 * {WT} ^ 2 + d2 * {WT} = u2 + 2 * k4 * t * {YT} := by
  obtain ⟨h1, h2⟩ := root_pos (3 * k1) (d1 + 3 * k3) {hAt} (by positivity) (by positivity) hh
  have hY : {YT} = (-(d1 + 3 * k3) + Real.sqrt ((d1 + 3 * k3) ^ 2 + 4 * (3 * k1) * {hAt})) / (2 * (3 * k1)) := rfl
  rw [← hY] at h1 h2
  obtain ⟨h3, h4⟩ := root_pos (2 * k5) d2 (u2 + 2 * k4 * t * {YT}) (by positivity) hd2 (by positivity)
  exact ⟨h1, h3, by linear_combination h2, by linear_combination h4⟩

theorem hA_cont {prm} : Continuous (hA {A}) := by unfold hA; fun_prop

theorem deriv_facts {prm} {pos} (t : ℝ) (ht : 0 < t) (hh : 0 < {hAt}) : ∃ yd wd : ℝ,
    HasDerivAt (Psi {A}) ({Psid.replace('yd','yd').replace('wd','wd')}) t ∧
    {S1} * yd - (6 * k2 * t + (d0 + 3 * k0)) = 0 ∧
    {S2} * wd - 2 * k4 * ({YT} + t * yd) = 0 := by
  have dh : HasDerivAt (hA {A}) (6 * k2 * t + (d0 + 3 * k0)) t := by
    have h := (((hasDerivAt_pow 2 t).const_mul (3 * k2)).add ((hasDerivAt_id' t).const_mul (d0 + 3 * k0))).add_const (u1 - u0)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [hA, {PI}]; try ring
    · push_cast; ring
  have hD1 : 0 < (d1 + 3 * k3) ^ 2 + 4 * (3 * k1) * {hAt} := by positivity
  have dY0 := (((dh.const_mul (4 * (3 * k1))).const_add ((d1 + 3 * k3) ^ 2)).sqrt hD1.ne').const_add (-(d1 + 3 * k3)) |>.div_const (2 * (3 * k1))
  obtain ⟨yd, hyd⟩ : ∃ yd, HasDerivAt (Yf {A}) yd t :=
    ⟨_, dY0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [Yf])⟩
  obtain ⟨hYp, -, -, -⟩ := facts {A} {H} t ht hh
  have hD2 : 0 < d2 ^ 2 + 4 * (2 * k5) * (u2 + 2 * k4 * t * {YT}) := by positivity
  have dIn := (((hasDerivAt_id' t).const_mul (2 * k4)).mul hyd).const_add u2
  have dW0 := (((dIn.const_mul (4 * (2 * k5))).const_add (d2 ^ 2)).sqrt (by simpa [{PI}] using hD2.ne')).const_add (-d2) |>.div_const (2 * (2 * k5))
  obtain ⟨wd, hwd⟩ : ∃ wd, HasDerivAt (Wf {A}) wd t :=
    ⟨_, dW0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [Wf, {PI}]; try ring_nf)⟩
  -- a neighbourhood of t where the relations hold
  have hnb : ∀ᶠ s in nhds t, 0 < s ∧ 0 < hA {A} s :=
    (Ioi_mem_nhds ht).and ((hA_cont {A}).continuousAt.eventually (lt_mem_nhds hh))
  refine ⟨yd, wd, ?_, ?_, ?_⟩
  · have h := ((((((hasDerivAt_id' t).const_mul (d0 + k0)).const_sub (u0 + u2 / 2)).add ((hyd.pow 2).const_mul k1)).sub
      ((hasDerivAt_pow 2 t).const_mul (2 * k2))).add (hyd.const_mul (2 * k3))).sub ((hwd.const_mul d2).div_const 2)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [Psi, {PI}]; try ring
    · push_cast; ring
  · have hL0 := ((hyd.pow 2).const_mul (3 * k1)).add (hyd.const_mul (d1 + 3 * k3))
    have hL : HasDerivAt (fun s => 3 * k1 * (Yf {A} s) ^ 2 + (d1 + 3 * k3) * Yf {A} s) _ t :=
      hL0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [{PI}])
    have heq : (fun s => 3 * k1 * (Yf {A} s) ^ 2 + (d1 + 3 * k3) * Yf {A} s) =ᶠ[nhds t] hA {A} := by
      filter_upwards [hnb] with s hs
      exact (facts {A} {H} s hs.1 hs.2).2.2.1
    have := (hL.congr_of_eventuallyEq heq.symm).unique dh
    norm_num at this; linear_combination this
  · have hL0 := ((hwd.pow 2).const_mul (2 * k5)).add (hwd.const_mul d2)
    have hL : HasDerivAt (fun s => 2 * k5 * (Wf {A} s) ^ 2 + d2 * Wf {A} s) _ t :=
      hL0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [{PI}])
    have hR : HasDerivAt (fun s => u2 + 2 * k4 * s * Yf {A} s) _ t :=
      dIn.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [{PI}]; try ring)
    have heq : (fun s => 2 * k5 * (Wf {A} s) ^ 2 + d2 * Wf {A} s) =ᶠ[nhds t] (fun s => u2 + 2 * k4 * s * Yf {A} s) := by
      filter_upwards [hnb] with s hs
      exact (facts {A} {H} s hs.1 hs.2).2.2.2
    have := (hL.congr_of_eventuallyEq heq.symm).unique hR
    norm_num at this; linear_combination this

theorem slope_neg {prm} {pos} (t : ℝ) (ht : 0 < t) (hh : 0 < {hAt}) (hP : Psi {A} t = 0) :
    ∃ p, HasDerivAt (Psi {A}) p t ∧ p < 0 := by
  obtain ⟨hYp, hWp, hQ1, hQ2⟩ := facts {A} {H} t ht hh
  obtain ⟨yd, wd, hd, hyp, hwp⟩ := deriv_facts {A} {H} t ht hh
  have hC : {f3(2,'t',YT,WT)} = 0 := by linear_combination -hQ2
  have hA0 : {f3(0,'t',YT,WT)} = 0 := by
    have : Psi {A} t = 0 := hP
    unfold Psi at this; linear_combination this - hC / 2
  have hB : {f3(1,'t',YT,WT)} = 0 := by
    simp only [hA] at hQ1; linear_combination hA0 + hQ1
  have hdet := det_pos t {YT} {WT} {A} ht hYp hWp {H} hA0 hB hC
  have key := slope_identity {A} t {YT} {WT} yd wd (by linear_combination hyp) (by linear_combination hwp)
  have hM : 0 < {M} := by positivity
  have hT : {T0} = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · exact h
  refine ⟨_, hd, ?_⟩
  have hS : 0 < {S1} * {S2} := by positivity
  have hPS : ({Psid}) * ({S1} * {S2}) = -({detT}) := by linear_combination hT
  by_contra hcon
  push Not at hcon
  have := mul_nonneg hcon hS.le
  linarith

end CSTR.Hand1547
"""
open('Hand1547Curve.lean','w').write(s)
