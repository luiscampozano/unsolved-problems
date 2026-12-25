import CSTR3.LeafSound

/-!
# Signs of polynomials in an open cone of ratios, and the tree of cases

`l_i = exp (Σ_h c_h R_hi)` with `c_h > 0`.  A polynomial in `l` times a monomial `exp (Σ_h c_h z_h)` is a polynomial in `X_h = exp c_h > 1`; if all
its coefficients in `X_h - 1` are `≥ 0`, it is positive (`dirOK`).  Other signs come from the hypotheses of the case, by an identity (`derOK`).
-/

namespace CSTR3.KB

open Finset

/-- `R_hi`. -/
def rg (R : List ℤ) (h i : ℕ) : ℤ := R.getD (3 * h + i) 0
/-- `l_i`. -/
noncomputable def lR (R : List ℤ) (c : ℕ → ℝ) (i : ℕ) : ℝ := Real.exp (c 0 * rg R 0 i + c 1 * rg R 1 i + c 2 * rg R 2 i)

def xE (R : List ℤ) (t : Tm) (h : ℕ) : ℤ := t.2.1 * rg R h 0 + t.2.2.1 * rg R h 1 + t.2.2.2 * rg R h 2
def mnZ : List ℤ → ℤ
  | [] => 0
  | [x] => x
  | x :: L => fZ (mnZ L) fun y => fZ x fun x => if x ≤ y then x else y
def mxZ : List ℤ → ℤ
  | [] => 0
  | [x] => x
  | x :: L => fZ (mxZ L) fun y => fZ x fun x => if x ≤ y then y else x

/-- Polynomial in `X - 1, Y - 1, Z - 1`, after a shift `z` of the exponents. -/
def qP (R : List ℤ) (z0 z1 z2 : ℤ) (n m : ℕ) : List Tm → P3
  | [] => P3.zero
  | t :: L => (qP R z0 z1 z2 n m L).f fun A => (fN (xE R t 0 - z0).toNat fun a => fN (xE R t 1 - z1).toNat fun b => fN (xE R t 2 - z2).toNat fun c => wP n m t.1 a b c).f fun B => B.add A
def okE (R : List ℤ) (z0 z1 z2 : ℤ) (L : List Tm) : Bool := L.all fun t => decide (z0 ≤ xE R t 0) && decide (z1 ≤ xE R t 1) && decide (z2 ≤ xE R t 2)

/-- Value of the shift. -/
noncomputable def sh (c : ℕ → ℝ) (z0 z1 z2 : ℤ) : ℝ := Real.exp (-(c 0 * z0 + c 1 * z1 + c 2 * z2))
lemma sh_pos (c : ℕ → ℝ) (z0 z1 z2 : ℤ) : 0 < sh c z0 z1 z2 := Real.exp_pos _

variable {n m : ℕ} {R : List ℤ} {c : ℕ → ℝ}

lemma term_val {z0 z1 z2 : ℤ} {t : Tm} (h0 : z0 ≤ xE R t 0) (h1 : z1 ≤ xE R t 1) (h2 : z2 ≤ xE R t 2) :
    (1 + (Real.exp (c 0) - 1)) ^ (xE R t 0 - z0).toNat * (1 + (Real.exp (c 1) - 1)) ^ (xE R t 1 - z1).toNat * (1 + (Real.exp (c 2) - 1)) ^ (xE R t 2 - z2).toNat =
      (lR R c 0 ^ t.2.1 * lR R c 1 ^ t.2.2.1 * lR R c 2 ^ t.2.2.2) * sh c z0 z1 z2 := by
  have k : ∀ (x : ℝ) (a b : ℤ), b ≤ a → (1 + (Real.exp x - 1)) ^ (a - b).toNat = Real.exp (x * (a - b)) := fun x a b hab => by
    rw [add_sub_cancel, ← Real.exp_nat_mul]
    congr 1
    have : (((a - b).toNat : ℤ) : ℝ) = ((a - b : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
    rw [show (((a - b).toNat : ℕ) : ℝ) = (((a - b).toNat : ℤ) : ℝ) by norm_cast, this]; push_cast; ring
  rw [k _ _ _ h0, k _ _ _ h1, k _ _ _ h2]
  simp only [lR, sh, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  simp only [xE]; push_cast; ring

lemma rep_qP {z0 z1 z2 : ℤ} : ∀ {L : List Tm}, okE R z0 z1 z2 L = true →
    Rep n m (Real.exp (c 0) - 1) (Real.exp (c 1) - 1) (Real.exp (c 2) - 1) (qP R z0 z1 z2 n m L) (tv (lR R c 0) (lR R c 1) (lR R c 2) L * sh c z0 z1 z2)
  | [], _ => by simpa [qP, tv] using (Rep.zero : Rep n m _ _ _ _ _)
  | t :: L, h => by
    simp only [okE, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    have := (rep_wP (n := n) (m := m) (p := Real.exp (c 0) - 1) (q := Real.exp (c 1) - 1) (r := Real.exp (c 2) - 1) t.1 (xE R t 0 - z0).toNat
      (xE R t 1 - z1).toNat (xE R t 2 - z2).toNat).add (rep_qP (L := L) (by simpa [okE, Bool.and_eq_true] using h3))
    rw [term_val h0 h1 h2] at this
    simp only [qP, P3.f_eq, fN_eq]
    convert this using 1
    simp only [tv, List.map_cons, List.sum_cons]; ring

def nz (x : P3) : Bool := match x.k with | .ofNat 0 => false | _ => true
lemma nz_ne {x : P3} (h : nz x = true) : x.k ≠ 0 := by
  obtain ⟨k, M, a, b, c⟩ := x
  intro h0; simp only at h0; subst h0; simp [nz] at h

/-- All the coefficients are `≥ 0`, not all zero. -/
def dirOK (R : List ℤ) (L : List Tm) : Bool :=
  fZ (mnZ (L.map fun t => xE R t 0)) fun z0 => fZ (mnZ (L.map fun t => xE R t 1)) fun z1 => fZ (mnZ (L.map fun t => xE R t 2)) fun z2 =>
  fN ((mxZ (L.map fun t => xE R t 0)) - z0 + 1).toNat fun n => fN ((mxZ (L.map fun t => xE R t 1)) - z1 + 1).toNat fun m =>
  okE R z0 z1 z2 L && (qP R z0 z1 z2 n m L).f fun P => nz P && P.nn n m

lemma dir_sound (hc : ∀ h, 0 < c h) {L : List Tm} (h : dirOK R L = true) : 0 < tv (lR R c 0) (lR R c 1) (lR R c 2) L := by
  simp only [dirOK, fZ_eq, fN_eq, P3.f_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e : ∀ i, 0 < Real.exp (c i) - 1 := fun i => by have := Real.one_lt_exp_iff.2 (hc i); linarith
  have := (nn_sound h3 (rep_qP (c := c) h1) (e 0).le (e 1).le (e 2).le).2 (nz_ne h2) (e 0) (e 1) (e 2)
  exact (mul_pos_iff_of_pos_right (sh_pos c _ _ _)).1 this

/-- `h · f · (shift) = Σ_t M_t · hyp_t · (shift) + N`, all of them with coefficients `≥ 0`. -/
structure Der where
  f : ℕ
  h : ℕ
  n : ℕ
  m : ℕ
  Ms : List (ℕ × ℕ)

def cpos (L : List Tm) : Bool := (!L.isEmpty) && L.all fun t => decide (0 < t.1)
def shq {α : Type} (R : List ℤ) (L : List Tm) (k : ℤ → ℤ → ℤ → α) : α :=
  fZ (mnZ (L.map fun t => xE R t 0)) fun z0 => fZ (mnZ (L.map fun t => xE R t 1)) fun z1 => fZ (mnZ (L.map fun t => xE R t 2)) fun z2 => k z0 z1 z2
def derS (R : List ℤ) (hy : List (List Tm)) (n m : ℕ) : List (ℕ × ℕ) → P3
  | [] => P3.zero
  | x :: M => (derS R hy n m M).f fun A => (shq R (hy.getD x.1 []) fun z0 z1 z2 => mulf (lP n m (dc x.2)) (qP R z0 z1 z2 n m (hy.getD x.1 []))).f fun B => B.add A
def derOK (R : List ℤ) (hy : List (List Tm)) (D : Der) : Bool :=
  cpos (dc D.h) && (D.Ms.all fun x => cpos (dc x.2) && shq R (hy.getD x.1 []) fun z0 z1 z2 => okE R z0 z1 z2 (hy.getD x.1 [])) &&
  shq R (dc D.f) fun z0 z1 z2 => okE R z0 z1 z2 (dc D.f) &&
    (addf (mulf (lP D.n D.m (dc D.h)) (qP R z0 z1 z2 D.n D.m (dc D.f))) (derS R hy D.n D.m D.Ms).neg).f fun z => z.nn D.n D.m

lemma cpos_pos {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) {L : List Tm} (h : cpos L = true) : 0 < tv p q r L := by
  simp only [cpos, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have : ∀ x ∈ L.map (fun t => (t.1 : ℝ) * (p ^ t.2.1 * q ^ t.2.2.1 * r ^ t.2.2.2)), 0 < x := fun x hx => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have : (0 : ℝ) < t.1 := by exact_mod_cast h2 t ht
    positivity
  refine List.sum_pos _ this ?_
  intro h3; rw [List.map_eq_nil_iff] at h3; subst h3; simp at h1

lemma der_sound (hc : ∀ h, 0 < c h) {hy : List (List Tm)} (H : ∀ i, 0 ≤ tv (lR R c 0) (lR R c 1) (lR R c 2) (hy.getD i [])) {D : Der}
    (h : derOK R hy D = true) : 0 ≤ tv (lR R c 0) (lR R c 1) (lR R c 2) (dc D.f) := by
  simp only [derOK, shq, fZ_eq, P3.f_eq, addf_eq, mulf_eq, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have e : ∀ i, 0 < Real.exp (c i) - 1 := fun i => by have := Real.one_lt_exp_iff.2 (hc i); linarith
  have hs : ∀ Ms : List (ℕ × ℕ), (∀ x ∈ Ms, cpos (dc x.2) = true ∧ okE R (mnZ ((hy.getD x.1 []).map fun t => xE R t 0))
      (mnZ ((hy.getD x.1 []).map fun t => xE R t 1)) (mnZ ((hy.getD x.1 []).map fun t => xE R t 2)) (hy.getD x.1 []) = true) →
      ∃ v, 0 ≤ v ∧ Rep D.n D.m (Real.exp (c 0) - 1) (Real.exp (c 1) - 1) (Real.exp (c 2) - 1) (derS R hy D.n D.m Ms) v := by
    intro Ms
    induction Ms with
    | nil => intro _; exact ⟨0, le_rfl, Rep.zero⟩
    | cons x M ih =>
      intro hM
      obtain ⟨v, v0, hv⟩ := ih fun y hy => hM y (by simp [hy])
      obtain ⟨k1, k2⟩ := hM x (by simp)
      have := ((rep_lP (n := D.n) (m := D.m) (p := Real.exp (c 0) - 1) (q := Real.exp (c 1) - 1) (r := Real.exp (c 2) - 1) (dc x.2)).mul
        (rep_qP (c := c) k2)).add hv
      refine ⟨_, ?_, by simpa only [derS, shq, fZ_eq, P3.f_eq, mulf_eq] using this⟩
      exact add_nonneg (mul_nonneg (cpos_pos (e 0) (e 1) (e 2) k1).le (mul_nonneg (H _) (sh_pos _ _ _ _).le)) v0
  obtain ⟨v, v0, hv⟩ := hs D.Ms h2
  have := (nn_sound h4 (((rep_lP (dc D.h)).mul (rep_qP (c := c) h3)).add hv.neg) (e 0).le (e 1).le (e 2).le).1
  have h5 : 0 ≤ tv (Real.exp (c 0) - 1) (Real.exp (c 1) - 1) (Real.exp (c 2) - 1) (dc D.h) * (tv (lR R c 0) (lR R c 1) (lR R c 2) (dc D.f) *
    sh c (mnZ ((dc D.f).map fun t => xE R t 0)) (mnZ ((dc D.f).map fun t => xE R t 1)) (mnZ ((dc D.f).map fun t => xE R t 2))) := by linarith
  have h6 := (mul_nonneg_iff_of_pos_left (cpos_pos (e 0) (e 1) (e 2) h1)).1 h5
  exact (mul_nonneg_iff_of_pos_right (sh_pos _ _ _ _)).1 h6

/-! ## Tree of cases -/

/-- Local factors: a hypothesis, a derived sign, a square. -/
inductive LE
  | hyp (i : ℕ)
  | der (D : Der)
  | sq (f : ℕ)

def LE.P (nn : ℕ) (hy : List (List Tm)) : LE → P3
  | .hyp i => lP nn nn (hy.getD i [])
  | .der D => lP nn nn (dc D.f)
  | .sq f => (lP nn nn (dc f)).f fun A => A.mul A
def LE.ok (R : List ℤ) (hy : List (List Tm)) : LE → Bool
  | .der D => derOK R hy D
  | _ => true
def LE.v (p q r : ℝ) (hy : List (List Tm)) : LE → ℝ
  | .hyp i => tv p q r (hy.getD i [])
  | .der D => tv p q r (dc D.f)
  | .sq f => tv p q r (dc f) * tv p q r (dc f)

inductive Tr
  | leaf (E : List LE) (L : LeafD)
  | node (f : ℕ) (a b : Tr)

def negT (L : List Tm) : List Tm := L.map fun t => (-t.1, t.2)
lemma tv_negT (p q r : ℝ) (L : List Tm) : tv p q r (negT L) = -tv p q r L := by
  induction L with
  | nil => simp [negT, tv]
  | cons t L ih => simp only [negT, tv, List.map_cons, List.sum_cons, List.map_map] at ih ⊢; rw [ih]; push_cast; ring

def chkTr (R : List ℤ) (nn n gl : ℕ) (σ : ℤ) (hT jT gT : ℕ → P3) : Tr → List (List Tm) → Bool
  | .leaf E L, hy => (E.all fun e => e.ok R hy) && wT (fun i => (E.getD i (.hyp 1000)).P nn hy) (fun lT => chkL nn n gl σ hT jT gT lT L) E.length []
  | .node f a b, hy => chkTr R nn n gl σ hT jT gT a (dc f :: hy) && chkTr R nn n gl σ hT jT gT b (negT (dc f) :: hy)

theorem chkTr_sound {nn n gl : ℕ} {rs : ℕ → Rx} {s : ℕ → ℤ} {σ : ℤ} {hT jT gT : ℕ → P3} {gv w : ℕ → ℝ} (hc : ∀ h, 0 < c h)
    (HT : ∀ t < n + 6, ∀ a < n, Rep nn nn (lR R c 0) (lR R c 1) (lR R c 2) (hT (t * n + a)) (hR (lR R c 0) (lR R c 1) (lR R c 2) rs s n t a))
    (HJ : ∀ x < 2, ∀ i < 3, ∀ j < 3, ∀ a < n, Rep nn nn (lR R c 0) (lR R c 1) (lR R c 2) (jT (((x * 3 + i) * 3 + j) * n + a))
      (jR (lR R c 0) (lR R c 1) (lR R c 2) rs x i j a))
    (GT : ∀ i, Rep nn nn (lR R c 0) (lR R c 1) (lR R c 2) (gT i) (gv i)) (g0 : ∀ i, 0 ≤ gv i) (g1 : ∀ i < gl, 0 < gv i)
    (hw : ∀ t < n + 6, 0 < ∑ a ∈ range n, hR (lR R c 0) (lR R c 1) (lR R c 2) rs s n t a * w a) :
    ∀ (T : Tr) (hy : List (List Tm)), (∀ i, 0 ≤ tv (lR R c 0) (lR R c 1) (lR R c 2) (hy.getD i [])) → chkTr R nn n gl σ hT jT gT T hy = true →
    0 ≤ (σ : ℝ) * (d3 (fun i j => ∑ a ∈ range n, w a * jR (lR R c 0) (lR R c 1) (lR R c 2) rs 0 i j a) +
      d3 fun i j => ∑ a ∈ range n, w a * jR (lR R c 0) (lR R c 1) (lR R c 2) rs 1 i j a) := by
  have lp : ∀ i, 0 ≤ lR R c i := fun i => (Real.exp_pos _).le
  intro T
  induction T with
  | leaf E L =>
    intro hy H h
    simp only [chkTr, wT_eq, Bool.and_eq_true, List.all_eq_true] at h
    set F : ℕ → LE := fun i => E.getD i (.hyp 1000) with hF
    refine chkL_sound (lv := fun i => if i < E.length then (F i).v (lR R c 0) (lR R c 1) (lR R c 2) hy else 0) (lp 0) (lp 1) (lp 2) h.2 HT HJ GT (fun i => ?_) g0 g1 (fun i => ?_) hw
    · unfold cut
      split
      · show Rep nn nn _ _ _ ((F i).P nn hy) _
        cases F i with
        | hyp i => exact rep_lP _
        | der D => exact rep_lP _
        | sq f => simp only [LE.P, P3.f_eq]; exact (rep_lP _).mul (rep_lP _)
      · exact Rep.zero
    · show 0 ≤ if i < E.length then (F i).v (lR R c 0) (lR R c 1) (lR R c 2) hy else 0
      split
      · rename_i hi
        have hm : F i ∈ E := by rw [hF]; simp only; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
        have ho := h.1 _ hm
        cases hFi : F i with
        | hyp i => exact H i
        | der D => rw [hFi] at ho; exact der_sound hc H ho
        | sq f => exact mul_self_nonneg _
      · exact le_rfl
  | node f a b iha ihb =>
    intro hy H h
    simp only [chkTr, Bool.and_eq_true] at h
    have ext : ∀ X : List Tm, 0 ≤ tv (lR R c 0) (lR R c 1) (lR R c 2) X → ∀ i, 0 ≤ tv (lR R c 0) (lR R c 1) (lR R c 2) ((X :: hy).getD i []) := fun X hX i => by
      cases i with
      | zero => simpa using hX
      | succ i => simpa using H i
    rcases le_total 0 (tv (lR R c 0) (lR R c 1) (lR R c 2) (dc f)) with h1 | h1
    · exact iha _ (ext _ h1) h.1
    · exact ihb _ (ext _ (by rw [tv_negT]; linarith)) h.2

end CSTR3.KB
