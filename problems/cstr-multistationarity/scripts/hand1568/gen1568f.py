import pickle, re, json, sys
exec(open('gen1568c.py').read().split("s=f\"\"\"import")[0])
sys.path.insert(0,'/home/claude/unsolved-problems/problems/cstr-multistationarity/scripts'); import classify as Cl
N={str(e['id']):e for e in json.load(open('/home/claude/unsolved-problems/problems/cstr-multistationarity/catalog/classification_r3_n3.json'))}
R=Cl.directed(N['1568']); a=[Cl.counts(r[0],3) for r in R]; b=[Cl.counts(r[1],3) for r in R]
fmt=lambda M: '![' + ', '.join('![' + ', '.join(map(str,v)) + ']' for v in M) + ']'
s=f"""import CSTR.Hand1568Curve

namespace CSTR.Hand1568

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

theorem on_curve {prm} {pos} (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (eA : {f3(0,'x','y','z')} = 0) (eB : {f3(1,'x','y','z')} = 0) (eC : {f3(2,'x','y','z')} = 0) :
    y = Yr {A} x ∧ z = Zf {A} x ∧ Psi {A} x = 0 := by
  have hQ : 2 * k5 * z ^ 2 + (d2 + k3) * z = u2 + k2 * x ^ 2 + 2 * k4 * y := by linear_combination -eC
  have hzc : z = Zc {A} x y := root_eq _ _ _ z (by positivity) (by positivity) hz hQ
  have hF : F {A} x y = 0 := by unfold F; rw [← hzc]; linear_combination eB
  have hyY : y = Yr {A} x := F_uniq {A} {H} x hx y _ hy (Yr_facts {A} {H} x hx).1 hF (Yr_facts {A} {H} x hx).2
  have hzZ : z = Zf {A} x := by unfold Zf; rw [← hyY]; exact hzc
  refine ⟨hyY, hzZ, ?_⟩
  unfold Psi; rw [← hyY, ← hzZ]; linear_combination eA

theorem core {prm} {pos} (x y z x' y' z' : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : 0 < x') (hy' : 0 < y') (hz' : 0 < z')
    (eA : {f3(0,'x','y','z')} = 0) (eB : {f3(1,'x','y','z')} = 0) (eC : {f3(2,'x','y','z')} = 0)
    (eA' : {f3(0,"x'","y'","z'")} = 0) (eB' : {f3(1,"x'","y'","z'")} = 0) (eC' : {f3(2,"x'","y'","z'")} = 0) :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨h1, h2, h3⟩ := on_curve {A} {H} x y z hx hy hz eA eB eC
  obtain ⟨h1', h2', h3'⟩ := on_curve {A} {H} x' y' z' hx' hy' hz' eA' eB' eC'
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

theorem atmostone_1568 (k : Fin 6 → ℝ) (u d x y : Fin 3 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field ({fmt(a)} : Fin 6 → Fin 3 → ℕ) {fmt(b)} k u d x i = 0) (hfy : ∀ i, CSTR.F.field ({fmt(a)} : Fin 6 → Fin 3 → ℕ) {fmt(b)} k u d y i = 0) : x = y := by
"""
P=lambda e: re.sub(r'\b([kdu])([0-5])\b', r'\1 \2', e)
for nm,i in [('A',0),('B',1),('C',2)]:
    for pt in 'xy':
        s+=f"  have E{nm}{pt} : {P(f3(i,pt+' 0',pt+' 1',pt+' 2'))} = 0 := by\n    have h := hf{pt} {i}; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h\n"
s+="""  obtain ⟨h0, h1, h2⟩ := core (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) (d 0) (d 1) (d 2) (u 0) (u 1) (u 2)
    (hk 0) (hk 1) (hk 2) (hk 3) (hk 4) (hk 5) (hd 0) (hd 1) (hd 2) (hu 0) (hu 1) (hu 2)
    (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (hx 0) (hx 1) (hx 2) (hy 0) (hy 1) (hy 2) EAx EBx ECx EAy EBy ECy
  funext i; fin_cases i <;> assumption

end CSTR.Hand1568
"""
open('Hand1568.lean','w').write(s)
