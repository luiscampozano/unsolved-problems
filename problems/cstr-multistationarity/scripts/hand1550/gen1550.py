import sympy as sp, pickle, re
from netlib import *
f,k,d,u=net('1550'); x,y,z=X
k0,k1,k2,k3,k4,k5=k; d0,d1,d2=d; u0,u1,u2=u
def L(e): return sp.sstr(sp.expand(e)).replace('**','^')
def Lt(e,v='t'): return re.sub(r'\bx\b',v,L(e))
P=pickle.load(open('detx_1550.pkl','rb')); C=pickle.load(open('comb1550.pkl','rb'))
prm="(k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ)"; args="k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2"
pos="(hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2)"
hargs="hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2"
fs=[L(g) for g in f]
def fsub(i,a,b,c): return re.sub(r'\bz\b',c,re.sub(r'\by\b',b,re.sub(r'\bx\b',a,fs[i])))
det=L(P['D'])
# ---- det module
coef=[0,0,0]
for (gi,m),l in P['lam']: coef[gi]+=l*m
lamsum=sum(l*m*sp.Symbol(f'u{gi}') for (gi,m),l in P['lam'])
detmod=f"""import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

namespace CSTR.Hand1550

/-- `det(-J) > 0` at every positive steady state of network 1550 (exact certificate, multiplier `x z`). -/
theorem det_pos (x y z : ℝ) {prm} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {pos}
    (hA : {fs[0]} = 0) (hB : {fs[1]} = 0) (hC : {fs[2]} = 0) : 0 < {det} := by
  have key : ({L(P['mult'])}) * ({det}) = {L(P['R'])} + ({L(lamsum)}) := by
    linear_combination ({L(-coef[0])}) * hA + ({L(-coef[1])}) * hB + ({L(-coef[2])}) * hC
  have hR : 0 < {L(P['R'])} + ({L(lamsum)}) := by positivity
  have hm : 0 < {L(P['mult'])} := by positivity
  rw [← key] at hR
  exact pos_of_mul_pos_right hR hm.le

end CSTR.Hand1550
"""
open('Hand1550Det.lean','w').write(detmod)
# ---- slope identity lemma (polynomial, free variables)
Y,Z,yp,zp=sp.symbols('Y Z yp zp')
c=C['coef']
def LY(e): return Lt(e)
ident=f"""import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic

namespace CSTR.Hand1550

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

/-- On the curve, the slope of `Ψ` times `2qa·Y + qb` is `-det(-J)` (a polynomial identity modulo the curve relations). -/
theorem slope_identity {prm} (t Y Z yp zp : ℝ)
    (hyp : {LY(C['hyp'])} = 0) (hzp : {LY(C['hzp'])} = 0) (hZ : {LY(C['hZ'])} = 0) (hQ : {LY(C['hQ'])} = 0) :
    ({LY(C['M'])}) * ({LY(C['T0'])}) = 0 := by
  linear_combination ({LY(c[0])}) * hyp + ({LY(c[1])}) * hzp + ({LY(c[2])}) * hZ + ({LY(c[3])}) * hQ

end CSTR.Hand1550
"""
open('Hand1550Id.lean','w').write(ident)
pickle.dump(dict(fs=fs,det=det),open('lean1550.pkl','wb'))
print(len(detmod),len(ident))
