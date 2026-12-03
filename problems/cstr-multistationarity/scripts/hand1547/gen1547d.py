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
N={str(e['id']):e for e in json.load(open('/home/claude/unsolved-problems/problems/cstr-multistationarity/catalog/classification_r3_n3.json'))}
R=Cl.directed(N['1547']); a=[Cl.counts(r[0],3) for r in R]; b=[Cl.counts(r[1],3) for r in R]
fmt=lambda M: '![' + ', '.join('![' + ', '.join(map(str,v)) + ']' for v in M) + ']'
s=f"""import CSTR.Hand1547Curve

namespace CSTR.Hand1547

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

theorem on_curve {prm} {pos} (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (eA : {f3(0,'x','y','z')} = 0) (eB : {f3(1,'x','y','z')} = 0) (eC : {f3(2,'x','y','z')} = 0) :
    y = Yf {A} x ∧ z = Wf {A} x ∧ Psi {A} x = 0 ∧ 0 < hA {A} x := by
  have hQ1 : 3 * k1 * y ^ 2 + (d1 + 3 * k3) * y = hA {A} x := by simp only [hA]; linear_combination eA - eB
  have hyY : y = Yf {A} x := root_eq _ _ _ y (by positivity) (by positivity) hy hQ1
  have hQ2 : 2 * k5 * z ^ 2 + d2 * z = u2 + 2 * k4 * x * y := by linear_combination -eC
  have hzW : z = Wf {A} x := by
    have := root_eq _ _ _ z (by positivity) hd2 hz hQ2
    rw [this, hyY]; rfl
  refine ⟨hyY, hzW, ?_, ?_⟩
  · unfold Psi; rw [← hyY, ← hzW]; linear_combination eA + eC / 2
  · rw [← hQ1]; positivity

theorem core {prm} {pos} (x y z x' y' z' : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : 0 < x') (hy' : 0 < y') (hz' : 0 < z')
    (eA : {f3(0,'x','y','z')} = 0) (eB : {f3(1,'x','y','z')} = 0) (eC : {f3(2,'x','y','z')} = 0)
    (eA' : {f3(0,"x'","y'","z'")} = 0) (eB' : {f3(1,"x'","y'","z'")} = 0) (eC' : {f3(2,"x'","y'","z'")} = 0) :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨h1, h2, h3, h4⟩ := on_curve {A} {H} x y z hx hy hz eA eB eC
  obtain ⟨h1', h2', h3', h4'⟩ := on_curve {A} {H} x' y' z' hx' hy' hz' eA' eB' eC'
  have main : ∀ a b : ℝ, a < b → 0 < a → 0 < hA {A} a → Psi {A} a = 0 → Psi {A} b = 0 → False := by
    intro a b hab ha hha hPa hPb
    have hht : ∀ t ∈ Set.Icc a b, 0 < t ∧ 0 < hA {A} t := by
      intro t ht
      have t0 : 0 < t := lt_of_lt_of_le ha ht.1
      refine ⟨t0, ?_⟩
      have e : hA {A} t = hA {A} a + (t - a) * (3 * k2 * (t + a) + (d0 + 3 * k0)) := by simp only [hA]; ring
      have : 0 ≤ (t - a) * (3 * k2 * (t + a) + (d0 + 3 * k0)) := mul_nonneg (by linarith [ht.1]) (by positivity)
      linarith
    have hd : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => -Psi {A} s) (-deriv (Psi {A}) t) t := by
      intro t ht
      obtain ⟨yd, wd, hdt, -, -⟩ := deriv_facts {A} {H} t (hht t ht).1 (hht t ht).2
      exact (hdt.differentiableAt.hasDerivAt).neg
    refine one_crossing (fun s => -Psi {A} s) (fun s => -deriv (Psi {A}) s) a b hab hd ?_ (by simp [hPa]) (by simp [hPb])
    intro t ht h0
    obtain ⟨p, hp, hneg⟩ := slope_neg {A} {H} t (hht t ht).1 (hht t ht).2 (by simpa using h0)
    rw [hp.deriv]; linarith
  rcases lt_trichotomy x x' with h | h | h
  · exact (main x x' h hx h4 h3 h3').elim
  · subst h; exact ⟨rfl, h1.trans h1'.symm, h2.trans h2'.symm⟩
  · exact (main x' x h hx' h4' h3' h3).elim

theorem atmostone_1547 (k : Fin 6 → ℝ) (u d x y : Fin 3 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field ({fmt(a)} : Fin 6 → Fin 3 → ℕ) {fmt(b)} k u d x i = 0) (hfy : ∀ i, CSTR.F.field ({fmt(a)} : Fin 6 → Fin 3 → ℕ) {fmt(b)} k u d y i = 0) : x = y := by
"""
P=lambda e: re.sub(r'\b([kdu])([0-5])\b', r'\1 \2', e)
for nm,i in [('A',0),('B',1),('C',2)]:
    for pt in 'xy':
        s+=f"  have E{nm}{pt} : {P(f3(i,pt+' 0',pt+' 1',pt+' 2'))} = 0 := by\n    have h := hf{pt} {i}; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h\n"
s+="""  obtain ⟨h0, h1, h2⟩ := core (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) (d 0) (d 1) (d 2) (u 0) (u 1) (u 2)
    (hk 0) (hk 1) (hk 2) (hk 3) (hk 4) (hk 5) (hd 0) (hd 1) (hd 2) (hu 0) (hu 1) (hu 2)
    (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (hx 0) (hx 1) (hx 2) (hy 0) (hy 1) (hy 2) EAx EBx ECx EAy EBy ECy
  funext i; fin_cases i <;> assumption

end CSTR.Hand1547
"""
open('Hand1547.lean','w').write(s)
