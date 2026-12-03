import pickle, re, json, sys
sys.path.insert(0,'/home/claude/unsolved-problems/problems/cstr-multistationarity/scripts'); import classify as Cl
Lp=pickle.load(open('lean1550.pkl','rb')); fs=Lp['fs']
A="k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2"
prm="(k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ)"
pos="(hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2)"
H="hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2"
def sub(s,m):
    for a,b in m.items(): s=re.sub(r'(?<![\w\'])'+re.escape(a)+r'(?![\w\'])',b,s)
    return s
def f3(i,a,b,c): return sub(fs[i],{'x':'§X','y':'§Y','z':'§Z'}).replace('§X',a).replace('§Y',b).replace('§Z',c)
N={str(e['id']):e for e in json.load(open('/home/claude/unsolved-problems/problems/cstr-multistationarity/catalog/classification_r3_n3.json'))}
R=Cl.directed(N['1550']); a=[Cl.counts(r[0],3) for r in R]; b=[Cl.counts(r[1],3) for r in R]
fmt=lambda M: '![' + ', '.join('![' + ', '.join(map(str,v)) + ']' for v in M) + ']'
def qa(t): return f"(qa {A} {t})"
def qb(t): return f"(qb {A} {t})"
def qc(t): return f"(qc {A} {t})"
s=f"""import CSTR.Hand1550Curve

namespace CSTR.Hand1550

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

/-- A positive steady state lies on the curve: `y = B(x)`, `z = C(x)`, `Ψ(x) = 0`. -/
theorem on_curve {prm} {pos} (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hA : {f3(0,'x','y','z')} = 0) (hB : {f3(1,'x','y','z')} = 0) (hC : {f3(2,'x','y','z')} = 0) :
    y = Yf {A} x ∧ z = Zf {A} x ∧ Psi {A} x = 0 := by
  have hqa := qa_pos {A} {H} x hx
  have hqb := qb_pos {A} {H} x hx
  have hQ : {qa('x')} * y ^ 2 + {qb('x')} * y = {qc('x')} := by
    simp only [qa, qb, qc]; linear_combination (-(d2 + k3 + k4 * x)) * hB - k4 * x * hC
  have hyY : y = Yf {A} x := by rw [root_eq _ _ _ y hqa hqb hy hQ]; rfl
  have hden : 0 < d2 + k3 + k4 * x := by positivity
  have hzZ : z = Zf {A} x := by
    unfold Zf; rw [← hyY]; field_simp; linear_combination hC
  refine ⟨hyY, hzZ, ?_⟩
  unfold Psi; rw [← hyY, ← hzZ]; linear_combination hA

/-- Two positive steady states of network 1550 coincide. -/
theorem core {prm} {pos} (x y z x' y' z' : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : 0 < x') (hy' : 0 < y') (hz' : 0 < z')
    (hA : {f3(0,'x','y','z')} = 0) (hB : {f3(1,'x','y','z')} = 0) (hC : {f3(2,'x','y','z')} = 0)
    (hA' : {f3(0,"x'","y'","z'")} = 0) (hB' : {f3(1,"x'","y'","z'")} = 0) (hC' : {f3(2,"x'","y'","z'")} = 0) :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨h1, h2, h3⟩ := on_curve {A} {H} x y z hx hy hz hA hB hC
  obtain ⟨h1', h2', h3'⟩ := on_curve {A} {H} x' y' z' hx' hy' hz' hA' hB' hC'
  have main : ∀ a b : ℝ, a < b → 0 < a → Psi {A} a = 0 → Psi {A} b = 0 → False := by
    intro a b hab ha hPa hPb
    have hd : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => -Psi {A} s) (-deriv (Psi {A}) t) t := by
      intro t ht
      obtain ⟨yd, zd, hdt, -, -⟩ := deriv_facts {A} {H} t (lt_of_lt_of_le ha ht.1)
      exact (hdt.differentiableAt.hasDerivAt).neg
    refine one_crossing (fun s => -Psi {A} s) (fun s => -deriv (Psi {A}) s) a b hab hd ?_ (by simp [hPa]) (by simp [hPb])
    intro t ht h0
    obtain ⟨p, hp, hneg⟩ := slope_neg {A} {H} t (lt_of_lt_of_le ha ht.1) (by simpa using h0)
    rw [hp.deriv]; linarith
  rcases lt_trichotomy x x' with h | h | h
  · exact (main x x' h hx h3 h3').elim
  · subst h; exact ⟨rfl, h1.trans h1'.symm, h2.trans h2'.symm⟩
  · exact (main x' x h hx' h3' h3).elim

theorem atmostone_1550 (k : Fin 6 → ℝ) (u d x y : Fin 3 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field ({fmt(a)} : Fin 6 → Fin 3 → ℕ) {fmt(b)} k u d x i = 0) (hfy : ∀ i, CSTR.F.field ({fmt(a)} : Fin 6 → Fin 3 → ℕ) {fmt(b)} k u d y i = 0) : x = y := by
"""
P=lambda e: re.sub(r'\b([kdu])([0-5])\b', r'\1 \2', e)
for nm,i in [('A',0),('B',1),('C',2)]:
    for pt in 'xy':
        s+=f"  have E{nm}{pt} : {P(f3(i,pt+' 0',pt+' 1',pt+' 2'))} = 0 := by\n    have h := hf{pt} {i}; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h\n"
s+="""  obtain ⟨h0, h1, h2⟩ := core (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) (d 0) (d 1) (d 2) (u 0) (u 1) (u 2)
    (hk 0) (hk 1) (hk 2) (hk 3) (hk 4) (hk 5) (hd 0) (hd 1) (hd 2) (hu 0) (hu 1) (hu 2)
    (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (hx 0) (hx 1) (hx 2) (hy 0) (hy 1) (hy 2) EAx EBx ECx EAy EBy ECy
  funext i; fin_cases i <;> assumption

end CSTR.Hand1550
"""
open('Hand1550.lean','w').write(s)
print(s[:300])
