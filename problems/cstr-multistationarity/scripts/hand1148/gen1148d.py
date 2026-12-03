import pickle, re, json, sys
exec(open('gen1148c.py').read().split("XT=f\"(Xf")[0])
sys.path.insert(0,'/home/claude/unsolved-problems/problems/cstr-multistationarity/scripts'); import classify as Cl
N_={str(e['id']):e for e in json.load(open('/home/claude/unsolved-problems/problems/cstr-multistationarity/catalog/classification_r3_n3.json'))}
R=Cl.directed(N_['1148']); a=[Cl.counts(r_[0],3) for r_ in R]; b=[Cl.counts(r_[1],3) for r_ in R]
fmt=lambda M: '![' + ', '.join('![' + ', '.join(map(str,v)) + ']' for v in M) + ']'
s=f"""import CSTR.Hand1148Curve

namespace CSTR.Hand1148

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

theorem z_facts {prm} {pos} (t : ℝ) (hr : 0 < r {A} t) :
    0 < Zf {A} t ∧ 4 * k5 * (Zf {A} t) ^ 2 + d2 * Zf {A} t = r {A} t :=
  root_pos (4 * k5) d2 (r {A} t) (by positivity) hd2 hr

theorem on_curve {prm} {pos} (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (eA : {f3(0,'x','y','z')} = 0) (eB : {f3(1,'x','y','z')} = 0) (eC : {f3(2,'x','y','z')} = 0) :
    x = Xf {A} y ∧ z = Zf {A} y ∧ Psi {A} y = 0 ∧ 0 < r {A} y ∧ 0 < N {A} y := by
  have hq1 : 4 * k5 * z ^ 2 + d2 * z = r {A} y := by simp only [r]; linear_combination eB - eC
  have hzZ : z = Zf {A} y := root_eq _ _ _ z (by positivity) hd2 hz hq1
  have hq2 : 2 * k2 * x ^ 2 = N {A} y := by simp only [N]; rw [← hzZ]; linear_combination eB + eC
  have hxX : x = Xf {A} y := by
    unfold Xf; rw [← hq2, show 2 * k2 * x ^ 2 / (2 * k2) = x ^ 2 by field_simp]; exact (Real.sqrt_sq hx.le).symm
  refine ⟨hxX, hzZ, ?_, by rw [← hq1]; positivity, by rw [← hq2]; positivity⟩
  unfold Psi; rw [← hxX, ← hzZ]; linear_combination eA

theorem core {prm} {pos} (x y z x' y' z' : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : 0 < x') (hy' : 0 < y') (hz' : 0 < z')
    (eA : {f3(0,'x','y','z')} = 0) (eB : {f3(1,'x','y','z')} = 0) (eC : {f3(2,'x','y','z')} = 0)
    (eA' : {f3(0,"x'","y'","z'")} = 0) (eB' : {f3(1,"x'","y'","z'")} = 0) (eC' : {f3(2,"x'","y'","z'")} = 0) :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := on_curve {A} {H} x y z hx hy hz eA eB eC
  obtain ⟨h1', h2', h3', h4', h5'⟩ := on_curve {A} {H} x' y' z' hx' hy' hz' eA' eB' eC'
  have main : ∀ a b : ℝ, a < b → 0 < a → 0 < r {A} a → 0 < N {A} a → Psi {A} a = 0 → Psi {A} b = 0 → False := by
    intro a b hab ha hra hNa hPa hPb
    have hadm : ∀ t ∈ Set.Icc a b, 0 < t ∧ 0 < r {A} t ∧ 0 < N {A} t := by
      intro t ht
      have t0 : 0 < t := lt_of_lt_of_le ha ht.1
      have hrt : r {A} a ≤ r {A} t := by
        have e : r {A} t = r {A} a + (t - a) * (4 * k4 * (t + a) + d1) := by simp only [r]; ring
        have : 0 ≤ (t - a) * (4 * k4 * (t + a) + d1) := mul_nonneg (by linarith [ht.1]) (by positivity)
        linarith
      have hrt' : 0 < r {A} t := by linarith
      obtain ⟨za, eza⟩ := z_facts {A} {H} a hra
      obtain ⟨zt, ezt⟩ := z_facts {A} {H} t hrt'
      have hzz : Zf {A} a ≤ Zf {A} t := by
        have key : (Zf {A} t - Zf {A} a) * (4 * k5 * (Zf {A} t + Zf {A} a) + d2) = r {A} t - r {A} a := by
          linear_combination ezt - eza
        have hf : 0 < 4 * k5 * (Zf {A} t + Zf {A} a) + d2 := by positivity
        by_contra hc; push Not at hc
        have : (Zf {A} t - Zf {A} a) * (4 * k5 * (Zf {A} t + Zf {A} a) + d2) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) hf
        linarith
      refine ⟨t0, hrt', ?_⟩
      have e : N {A} t - N {A} a = d1 * (t - a) + d2 * (Zf {A} t - Zf {A} a) + 2 * k3 * (t * Zf {A} t - a * Zf {A} a) := by
        simp only [N]; ring
      have : a * Zf {A} a ≤ t * Zf {A} t := mul_le_mul ht.1 hzz za.le t0.le
      nlinarith [ht.1, mul_nonneg (sub_nonneg.2 ht.1) hd1.le, mul_nonneg (sub_nonneg.2 hzz) hd2.le]
    have hd : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => -Psi {A} s) (-deriv (Psi {A}) t) t := by
      intro t ht
      obtain ⟨x1, x2, x3⟩ := hadm t ht
      obtain ⟨xd, zd, hdt, -, -⟩ := deriv_facts {A} {H} t x1 x2 x3
      exact (hdt.differentiableAt.hasDerivAt).neg
    refine one_crossing (fun s => -Psi {A} s) (fun s => -deriv (Psi {A}) s) a b hab hd ?_ (by simp [hPa]) (by simp [hPb])
    intro t ht h0
    obtain ⟨x1, x2, x3⟩ := hadm t ht
    obtain ⟨p, hp, hneg⟩ := slope_neg {A} {H} t x1 x2 x3 (by simpa using h0)
    rw [hp.deriv]; linarith
  rcases lt_trichotomy y y' with h | h | h
  · exact (main y y' h hy h4 h5 h3 h3').elim
  · subst h; exact ⟨h1.trans h1'.symm, rfl, h2.trans h2'.symm⟩
  · exact (main y' y h hy' h4' h5' h3' h3).elim

theorem atmostone_1148 (k : Fin 6 → ℝ) (u d x y : Fin 3 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field ({fmt(a)} : Fin 6 → Fin 3 → ℕ) {fmt(b)} k u d x i = 0) (hfy : ∀ i, CSTR.F.field ({fmt(a)} : Fin 6 → Fin 3 → ℕ) {fmt(b)} k u d y i = 0) : x = y := by
"""
P=lambda e: re.sub(r'\b([kdu])([0-5])\b', r'\1 \2', e)
for nm,i in [('A',0),('B',1),('C',2)]:
    for pt in 'xy':
        s+=f"  have E{nm}{pt} : {P(f3(i,pt+' 0',pt+' 1',pt+' 2'))} = 0 := by\n    have h := hf{pt} {i}; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h\n"
s+="""  obtain ⟨h0, h1, h2⟩ := core (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) (d 0) (d 1) (d 2) (u 0) (u 1) (u 2)
    (hk 0) (hk 1) (hk 2) (hk 3) (hk 4) (hk 5) (hd 0) (hd 1) (hd 2) (hu 0) (hu 1) (hu 2)
    (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (hx 0) (hx 1) (hx 2) (hy 0) (hy 1) (hy 2) EAx EBx ECx EAy EBy ECy
  funext i; fin_cases i <;> assumption

end CSTR.Hand1148
"""
open('Hand1148.lean','w').write(s)
