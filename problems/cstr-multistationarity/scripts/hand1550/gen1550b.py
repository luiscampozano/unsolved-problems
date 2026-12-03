import sympy as sp, pickle, re
from netlib import *
f,k,d,u=net('1550'); x,y,z=X
def L(e): return sp.sstr(sp.expand(e)).replace('**','^')
def Lt(e,v='t'): return re.sub(r'\bx\b',v,L(e))
C=pickle.load(open('comb1550.pkl','rb')); Lp=pickle.load(open('lean1550.pkl','rb')); fs=Lp['fs']
def fsub(i,a,b,c): return re.sub(r'\bz\b',c,re.sub(r'\by\b',b,re.sub(r'\bx\b',a,fs[i])))
prm="(k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ)"; A="k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2"
pos="(hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2)"
H="hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2"
qa,qb,qc,den=C['qa'],C['qb'],C['qc'],C['den']
dqa,dqb,dqc=[sp.diff(e,x) for e in (qa,qb,qc)]
Psid=C['Psid']; T0=C['T0']; M=C['M']
det=Lp['det']
s=f"""import CSTR.HandTop
import CSTR.Hand1550Det
import CSTR.Hand1550Id
import CSTR.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Network 1550 (A ⇌ 2B, 2A ⇌ C, A + C ⇌ B) by reduction to one variable

`fC = 0` gives `C = (u₂ + k₂A² + k₅B)/(d₂ + k₃ + k₄A)`, and `(d₂+k₃+k₄A)·fB + k₄A·fC = 0` is a quadratic
`qa B² + qb B = qc` with `qa, qb, qc > 0`, so B is its positive root. The steady states are the zeros of
`Ψ(A) = fA(A, B(A), C(A))`. At each zero, `Ψ′·(2qa·B + qb) = -det(-J) < 0` (`slope_identity`, `det_pos`),
so `Ψ` crosses zero only once (`CSTR.one_crossing`).
-/

namespace CSTR.Hand1550

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false

theorem root_eq (a b c s : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (h : a * s ^ 2 + b * s = c) :
    s = (-b + Real.sqrt (b ^ 2 + 4 * a * c)) / (2 * a) := by
  have h1 : Real.sqrt (b ^ 2 + 4 * a * c) = 2 * a * s + b := by
    rw [show b ^ 2 + 4 * a * c = (2 * a * s + b) ^ 2 by rw [← h]; ring]
    exact Real.sqrt_sq (by positivity)
  rw [h1]; field_simp; ring

section
variable {prm}
noncomputable def qa (t : ℝ) : ℝ := {Lt(qa)}
noncomputable def qb (t : ℝ) : ℝ := {Lt(qb)}
noncomputable def qc (t : ℝ) : ℝ := {Lt(qc)}
noncomputable def Yf (t : ℝ) : ℝ := (-qb k1 k3 k4 k5 d1 d2 t + Real.sqrt ((qb k1 k3 k4 k5 d1 d2 t) ^ 2 + 4 * qa k1 k3 k4 d2 t * qc k0 k2 k3 k4 d2 u1 u2 t)) / (2 * qa k1 k3 k4 d2 t)
noncomputable def Zf (t : ℝ) : ℝ := (u2 + k2 * t ^ 2 + k5 * Yf k0 k1 k2 k3 k4 k5 d1 d2 u1 u2 t) / ({Lt(den)})
noncomputable def Psi (t : ℝ) : ℝ := {fsub(0,'t','(Yf k0 k1 k2 k3 k4 k5 d1 d2 u1 u2 t)','(Zf k0 k1 k2 k3 k4 k5 d1 d2 u1 u2 t)')}
end
"""
open('Hand1550_head.lean','w').write(s)
pickle.dump(dict(Psid=L(Psid),T0=L(T0),M=L(M),dqa=Lt(dqa),dqb=Lt(dqb),dqc=Lt(dqc),den=Lt(den),qa=Lt(qa),qb=Lt(qb),qc=Lt(qc)),open('strs1550.pkl','wb'))
print(s[-900:])
