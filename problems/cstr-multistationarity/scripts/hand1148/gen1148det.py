import sympy as sp, pickle, itertools, re
from netlib import *
f,k,d,u=net('1148'); x,y,z=X
k0,k1,k2,k3,k4,k5=k; d0,d1,d2=d
def L(e): return sp.sstr(sp.expand(e)).replace('**','^')
C=pickle.load(open('cases1148_exact.pkl','rb'))
prm="(k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ)"
pos="(hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2)"
fs=[L(g) for g in f]
J=sp.Matrix(f).jacobian(X); det=L(sp.expand((-J).det()))
P=d1*d2+4*d1*k5*z+4*d2*k4*y; W=d1*y+d2*z+8*k4*y**2+8*k5*z**2
gJ=sp.expand(k2*x**2-k3*y*z); gW=sp.expand(k3*W-P); ga=sp.expand(2*k4*y**2-2*k5*z**2)
G0=[sp.expand(u[s]-f[s]) for s in range(3)]
cases={'1a':['eJ','eW','ea'],'1b':['eJ','eW','ea'],'2':['eJ','eW'],'3':['eJ','eW'],'4':['eJ','eW']}
def block(c, indent):
    D=C[c]; G=D['G']; n0=3; ext=cases[c]
    base=['g0','g1','g2']+ext
    names=list(base)
    for a,b in itertools.combinations_with_replacement(range(len(base)),2): names.append(f'({base[a]} * {base[b]})')
    assert len(names)==len(G)
    terms=' + '.join(f'({L(l)}) * ({L(m)}) * {names[gi]}' for (gi,m),l in D['lam'])
    R=L(D['R'])
    sp_=' '*indent
    return (f"{sp_}have key : x * ({det}) = {R} + ({terms}) := by\n"
            f"{sp_}  subst hg0 hg1 hg2 heJ heW{' hea' if len(ext)==3 else ''}; ring\n"
            f"{sp_}have hR : 0 < {R} + ({terms}) := by positivity\n"
            f"{sp_}rw [← key] at hR\n"
            f"{sp_}exact pos_of_mul_pos_right hR hx.le\n")
def evars(c):
    # extra generator definitions per case
    s={'1a':[('eJ',L(gJ)),('eW',L(gW)),('ea',L(ga))],'1b':[('eJ',L(gJ)),('eW',L(gW)),('ea',L(-ga))],
       '2':[('eJ',L(gJ)),('eW',L(-gW))],'3':[('eJ',L(-gJ)),('eW',L(gW))],'4':[('eJ',L(-gJ)),('eW',L(-gW))]}[c]
    return s
out=f"""import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/-!
# `det(-J) > 0` at every positive steady state of network 1148

Split by the signs of the net flux `k₂A² − k₃BC` of `2A ⇌ B + C`, of `k₃W − P` (two blocks of the
determinant) and, in one case, of `2k₄B² − 2k₅C²`; each case has an exact certificate
`x·det(−J) = R + Σ λ·m·g` with `R` a polynomial with positive coefficients and `g ≥ 0`.
-/

namespace CSTR.Hand1148

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

theorem det_case (c : ℕ) (x y z : ℝ) {prm} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {pos}
    (g0 g1 g2 : ℝ) (hg0 : g0 = {L(G0[0])}) (hg1 : g1 = {L(G0[1])}) (hg2 : g2 = {L(G0[2])})
    (p0 : 0 < g0) (p1 : 0 < g1) (p2 : 0 < g2) : True := trivial
"""
thm=f"""
theorem det_pos (x y z : ℝ) {prm} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {pos}
    (hA : {fs[0]} = 0) (hB : {fs[1]} = 0) (hC : {fs[2]} = 0) : 0 < {det} := by
  obtain ⟨g0, hg0⟩ : ∃ g : ℝ, g = {L(G0[0])} := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g : ℝ, g = {L(G0[1])} := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g : ℝ, g = {L(G0[2])} := ⟨_, rfl⟩
  have e0 : g0 = u0 := by rw [hg0]; linear_combination -hA
  have p0 : 0 < g0 := by rw [e0]; exact hu0
  have e1 : g1 = u1 := by rw [hg1]; linear_combination -hB
  have p1 : 0 < g1 := by rw [e1]; exact hu1
  have e2 : g2 = u2 := by rw [hg2]; linear_combination -hC
  have p2 : 0 < g2 := by rw [e2]; exact hu2
  rcases le_total 0 ({L(gJ)}) with hJ | hJ <;> rcases le_total 0 ({L(gW)}) with hW | hW
"""
def caseblock(c, extra_intro, indent=4):
    ev=evars(c); s=''
    sp_=' '*indent
    for nm,ex in ev:
        s+=f"{sp_}obtain ⟨{nm}, h{nm}⟩ : ∃ g : ℝ, g = {ex} := ⟨_, rfl⟩\n"
    return s
# case order from rcases: (J≥0,W≥0) -> 1a/1b ; (J≥0,W≤0) -> 2 ; (J≤0,W≥0) -> 3 ; (J≤0,W≤0) -> 4
def nonneg_lines(c, indent):
    sp_=' '*indent
    m={'1a':["hJ","hW","ha"],'1b':["hJ","hW","ha"],'2':["hJ","hW"],'3':["hJ","hW"],'4':["hJ","hW"]}[c]
    ev=evars(c); s=''
    for (nm,ex),hyp in zip(ev,m):
        s+=f"{sp_}have q{nm} : 0 ≤ {nm} := by rw [h{nm}]; linarith\n"
    return s
thm+="  · rcases le_total 0 ("+L(ga)+") with ha | ha\n"
for c in ['1a','1b']:
    thm+="    · "+caseblock(c,None,6).lstrip()+nonneg_lines(c,6)+block(c,6)
for c in ['2','3','4']:
    thm+="  · "+caseblock(c,None,4).lstrip()+nonneg_lines(c,4)+block(c,4)
thm+="\nend CSTR.Hand1148\n"
out=out.replace("""theorem det_case (c : ℕ) (x y z : ℝ) {prm} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {pos}
    (g0 g1 g2 : ℝ) (hg0 : g0 = {L(G0[0])}) (hg1 : g1 = {L(G0[1])}) (hg2 : g2 = {L(G0[2])})
    (p0 : 0 < g0) (p1 : 0 < g1) (p2 : 0 < g2) : True := trivial
""","")
out=re.sub(r"theorem det_case.*?trivial\n","",out,flags=re.S)
open('Hand1148Det.lean','w').write(out+thm)
print('ok')
