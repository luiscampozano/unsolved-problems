import sympy as sp, pickle, re, json, sys
from netlib import *
sys.path.insert(0,'/home/claude/unsolved-problems/problems/cstr-multistationarity/scripts'); import classify as Cl
f,k,d,u=net('1547'); x,y,z=X
def L(e): return sp.sstr(sp.expand(e)).replace('**','^')
def sub(s,m):
    for a,b in m.items(): s=re.sub(r'(?<![\w\'])'+re.escape(a)+r'(?![\w\'])','§'+a+'§',s)
    for a,b in m.items(): s=s.replace('§'+a+'§',b)
    return s
A="k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2"
prm="(k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ)"
pos="(hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2)"
H="hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2"
fs=[L(g) for g in f]
def f3(i,a,b,c): return sub(fs[i],{'x':a,'y':b,'z':c})
D=pickle.load(open('detlc1547.pkl','rb')); C=pickle.load(open('comb1547.pkl','rb'))
det=L(D['det'])
# ---------- Det
detmod=f"""import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

namespace CSTR.Hand1547

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

/-- `det(-J) > 0` at every positive steady state of network 1547 (exact certificate). -/
theorem det_pos (x y z : ℝ) {prm} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {pos}
    (hA : {fs[0]} = 0) (hB : {fs[1]} = 0) (hC : {fs[2]} = 0) : 0 < {det} := by
  have key : ({L(D['lhs_mult'])}) * ({det}) = {L(D['R'])} + ({L(D['lamsum'])}) := by
    linear_combination ({L(D['q'][0])}) * hA + ({L(D['q'][1])}) * hB + ({L(D['q'][2])}) * hC
  have hR : 0 < {L(D['R'])} + ({L(D['lamsum'])}) := by positivity
  have hm : 0 < {L(D['lhs_mult'])} := by positivity
  rw [← key] at hR
  exact pos_of_mul_pos_right hR hm.le

end CSTR.Hand1547
"""
open('Hand1547Det.lean','w').write(detmod)
# ---------- Id
def Lt(e): return sub(L(e),{'x':'t'})
c=C['coef']
idmod=f"""import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic

namespace CSTR.Hand1547

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

theorem slope_identity {prm} (t Y W yd wd : ℝ)
    (hyp : {Lt(C['hyp'])} = 0) (hwp : {Lt(C['hwp'])} = 0) :
    ({Lt(C['M'])}) * ({Lt(C['T0'])}) = 0 := by
  linear_combination ({Lt(c[0])}) * hyp + ({Lt(c[1])}) * hwp

end CSTR.Hand1547
"""
open('Hand1547Id.lean','w').write(idmod)
pickle.dump(dict(fs=fs,det=det,Psid=L(C['Psid']),T0=L(C['T0']),M=L(C['M'])),open('strs1547.pkl','wb'))
print('ok')
