import CSTR3.KronB
import CSTR3.Core

/-!
# Arithmetic with packed polynomials

`P3` is a polynomial in three variables, packed in one integer (`KronB.lean`), with bounds for its degrees and for the sum of the
absolute values of its coefficients.  `Rep x v`: `v` is the value of that polynomial at the real point `(p, q, r)`.  The operations of
`P3` follow those of real numbers.  At the end there are three tests: `isZ` (the value is zero), `nn` (it is `≥ 0` when `p, q, r ≥ 0`) and
`pos`.
-/

namespace CSTR3.KB

structure P3 where
  k : ℤ
  M : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

def mx (x y : ℕ) : ℕ := bif Nat.ble x y then y else x
lemma mx_l (x y : ℕ) : x ≤ mx x y := by unfold mx; cases h : Nat.ble x y <;> simp_all [Nat.ble_eq]
lemma mx_r (x y : ℕ) : y ≤ mx x y := by
  unfold mx; cases h : Nat.ble x y
  · have : ¬ x ≤ y := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; exact absurd h (by decide)
    simp only [cond_false]; omega
  · simp

namespace P3
def add (x y : P3) : P3 := ⟨x.k + y.k, x.M + y.M, mx x.a y.a, mx x.b y.b, mx x.c y.c⟩
def mul (x y : P3) : P3 := ⟨x.k * y.k, x.M * y.M, x.a + y.a, x.b + y.b, x.c + y.c⟩
def con (z : ℤ) : P3 := ⟨z, z.natAbs, 0, 0, 0⟩
def neg (x : P3) : P3 := ⟨-x.k, x.M, x.a, x.b, x.c⟩
def zero : P3 := ⟨0, 0, 0, 0, 0⟩
end P3

/-- `k z`, evaluating `z` first. -/
def fZ {α : Type} (z : ℤ) (k : ℤ → α) : α := match z with
  | .ofNat n => fN n fun n => k (.ofNat n)
  | .negSucc n => fN n fun n => k (.negSucc n)
lemma fZ_eq {α : Type} (z : ℤ) (k : ℤ → α) : fZ z k = k z := by cases z <;> simp [fZ, fN_eq]

/-- `k x`, evaluating `x` first. -/
def P3.f {α : Type} (x : P3) (k : P3 → α) : α := match x with
  | ⟨z, M, a, b, c⟩ => fZ z fun z => fN M fun M => fN a fun a => fN b fun b => fN c fun c => k ⟨z, M, a, b, c⟩
@[simp] lemma P3.f_eq {α : Type} (x : P3) (k : P3 → α) : x.f k = k x := by simp [P3.f, fZ_eq, fN_eq]

variable {n m : ℕ} {p q r : ℝ} {x y : P3} {v w : ℝ}

def Rep (n m : ℕ) (p q r : ℝ) (x : P3) (v : ℝ) : Prop := Rp n m p q r x.a x.b x.c x.M x.k v

lemma Rep.add (h : Rep n m p q r x v) (h' : Rep n m p q r y w) : Rep n m p q r (x.add y) (v + w) :=
  (Rp.mono h (mx_l _ _) (mx_l _ _) (mx_l _ _) le_rfl).add (Rp.mono h' (mx_r _ _) (mx_r _ _) (mx_r _ _) le_rfl)
lemma Rep.mul (h : Rep n m p q r x v) (h' : Rep n m p q r y w) : Rep n m p q r (x.mul y) (v * w) := Rp.mul h h'
lemma Rep.neg (h : Rep n m p q r x v) : Rep n m p q r x.neg (-v) := Rp.neg h
lemma Rep.zero : Rep n m p q r P3.zero 0 := Rp.zero
lemma Rep.con (z : ℤ) : Rep n m p q r (P3.con z) z :=
  ⟨[(z, 0, 0, 0)], by simp [P3.con], by simp [tn, P3.con], by simp [tk, ix, P3.con], by simp [tv]⟩

/-- One term. -/
def tP (n m : ℕ) (t : Tm) : P3 := ⟨t.1 * (Bs : ℤ) ^ ix n m t, t.1.natAbs, t.2.1, t.2.2.1, t.2.2.2⟩
lemma rep_tP (t : Tm) : Rep n m p q r (tP n m t) (t.1 * (p ^ t.2.1 * q ^ t.2.2.1 * r ^ t.2.2.2)) :=
  ⟨[t], by simp [tP], by simp [tn, tP], by simp [tk, tP], by simp [tv]⟩

/-- A list of terms. -/
def lP (n m : ℕ) : List Tm → P3
  | [] => P3.zero
  | t :: L => (lP n m L).f fun A => (tP n m t).f fun B => B.add A
lemma rep_lP : ∀ L : List Tm, Rep n m p q r (lP n m L) (tv p q r L)
  | [] => by simpa [lP, tv] using (Rep.zero : Rep n m p q r _ _)
  | t :: L => by
    have := (rep_tP (n := n) (m := m) (p := p) (q := q) (r := r) t).add (rep_lP L)
    simpa [lP, tv] using this

/-- Sum and product of evaluated terms. -/
def addf (x y : P3) : P3 := x.f fun x => y.f fun y => x.add y
def mulf (x y : P3) : P3 := x.f fun x => y.f fun y => x.mul y
lemma addf_eq (x y : P3) : addf x y = x.add y := by simp [addf]
lemma mulf_eq (x y : P3) : mulf x y = x.mul y := by simp [mulf]

/-- `Σ_{a<n} F a`. -/
def sP : ℕ → (ℕ → P3) → P3
  | 0, _ => P3.zero
  | k + 1, F => (sP k F).f fun A => (F k).f fun B => A.add B
lemma rep_sP {F : ℕ → P3} {f : ℕ → ℝ} : ∀ k, (∀ a < k, Rep n m p q r (F a) (f a)) →
    Rep n m p q r (sP k F) (∑ a ∈ Finset.range k, f a)
  | 0, _ => by simpa [sP] using (Rep.zero : Rep n m p q r _ _)
  | k + 1, h => by
    rw [Finset.sum_range_succ]
    simpa [sP] using (rep_sP k fun a ha => h a (by omega)).add (h k (by omega))

/-! ## Tables -/

/-- Entry `i` of a list (by recursors: fast in the kernel). -/
def gt (l : List P3) : ℕ → P3 := List.rec (fun _ => P3.zero) (fun x _ ih i => Nat.rec x (fun j _ => ih j) i) l
lemma gt_eq (l : List P3) (i : ℕ) : gt l i = l.getD i P3.zero := by
  induction l generalizing i with
  | nil => simp [gt]
  | cons x l ih => cases i with
    | zero => simp [gt]
    | succ i => simpa [gt] using ih i

/-- A table of `k` evaluated entries. -/
def wT {α : Type} (F : ℕ → P3) (κ : (ℕ → P3) → α) : ℕ → List P3 → α
  | 0, acc => κ (gt acc)
  | k + 1, acc => (F k).f fun x => wT F κ k (x :: acc)
def cut (k : ℕ) (F : ℕ → P3) (i : ℕ) : P3 := if i < k then F i else P3.zero
lemma wT_aux {α : Type} (F : ℕ → P3) (κ : (ℕ → P3) → α) : ∀ k acc,
    wT F κ k acc = κ fun i => ((List.range k).map F ++ acc).getD i P3.zero
  | 0, acc => by simp only [wT, List.range_zero, List.map_nil, List.nil_append]; congr 1; funext i; exact gt_eq acc i
  | k + 1, acc => by simp only [wT, P3.f_eq, wT_aux F κ k, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append]
lemma wT_eq {α : Type} (F : ℕ → P3) (κ : (ℕ → P3) → α) (k : ℕ) : wT F κ k [] = κ (cut k F) := by
  rw [wT_aux]; congr 1; funext i
  simp only [List.append_nil, cut]
  split
  · rename_i h; simp [List.getD, h]
  · rename_i h; simp [List.getD, h]
lemma rep_cut {k : ℕ} {F : ℕ → P3} {f : ℕ → ℝ} (h : ∀ i < k, Rep n m p q r (F i) (f i)) (i : ℕ) (hi : i < k) :
    Rep n m p q r (cut k F i) (f i) := by unfold cut; rw [if_pos hi]; exact h i hi

/-! ## Tests -/

def P3.isZ (n m : ℕ) (x : P3) : Bool := (match x.k with | .ofNat z => Nat.beq z 0 | .negSucc _ => false) &&
  Nat.blt x.a n && Nat.blt x.b m && Nat.blt x.M (2 ^ 127)

lemma small_zero (E : ℕ) : Small E 0 := fun e _ => by simp

lemma isZ_sound (h : x.isZ n m = true) (hx : Rep n m p q r x v) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) : v = 0 := by
  obtain ⟨k, M, a, b, c⟩ := x
  simp only [P3.isZ, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have k0 : k = ((0 : ℕ) : ℤ) := by
    cases k with
    | ofNat z => simp only [Nat.beq_eq] at h0; subst h0; rfl
    | negSucc z => simp at h0
  subst k0
  have e1 := (Rp.sign (k := 0) hx h1 h2 h3 (small_zero _) hp hq hr).1
  have e2 := (Rp.sign (k := 0) (by simpa using Rp.neg hx) h1 h2 h3 (small_zero _) hp hq hr).1
  linarith

def mkM (E : ℕ) : ℕ := 2 ^ 127 * (Bs ^ E - 1) / (Bs - 1)

def P3.nn (n m : ℕ) (x : P3) : Bool := (match x.k with
    | .ofNat z => fN (n * (m * (x.c + 1))) fun E => fN (mkM E) fun w =>
        Nat.beq (w * (Bs - 1)) (2 ^ 127 * (Bs ^ E - 1)) && Nat.beq (z &&& w) 0
    | .negSucc _ => false) && Nat.blt x.a n && Nat.blt x.b m && Nat.blt x.M (2 ^ 127)

lemma nn_sound (h : x.nn n m = true) (hx : Rep n m p q r x v) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    0 ≤ v ∧ (x.k ≠ 0 → 0 < p → 0 < q → 0 < r → 0 < v) := by
  obtain ⟨k, M, a, b, c⟩ := x
  simp only [P3.nn, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  cases k with
  | negSucc z => simp at h0
  | ofNat z =>
    simp only [fN_eq, Bool.and_eq_true, Nat.beq_eq] at h0
    have := Rp.sign (k := z) hx h1 h2 h3 (small_of_land h0.1 h0.2) hp hq hr
    exact ⟨this.1, fun hz => this.2 (by rintro rfl; exact hz rfl)⟩

/-! ## Terms given by monomials in `X = 1 + p`, `Y = 1 + q`, `Z = 1 + r` -/

/-- `z X^a Y^b Z^c`. -/
def wP (n m : ℕ) (z : ℤ) (a b c : ℕ) : P3 :=
  ⟨z * ((1 + Bs) ^ a * (1 + Bs ^ n) ^ b * (1 + Bs ^ (n * m)) ^ c : ℕ), z.natAbs * 2 ^ (a + b + c), a, b, c⟩
lemma rep_wP (z : ℤ) (a b c : ℕ) : Rep n m p q r (wP n m z a b c) (z * ((1 + p) ^ a * (1 + q) ^ b * (1 + r) ^ c)) := by
  have h := ((Rp.onep (n := n) (m := m) (p := p) (q := q) (r := r)).pow a).mul (Rp.oneq.pow b) |>.mul (Rp.oner.pow c)
  have h' := h.mono (a' := a) (b' := b) (c' := c) (M' := 2 ^ (a + b + c)) (by simp) (by simp) (by simp) (by rw [pow_add, pow_add])
  have h2 := (Rep.con (n := n) (m := m) (p := p) (q := q) (r := r) z).mul (y := ⟨_, _, _, _, _⟩) h'
  unfold Rep at h2 ⊢
  convert h2 using 1
  · simp [wP, P3.mul, P3.con]
  · simp [wP, P3.mul, P3.con]
  · simp [wP, P3.mul, P3.con]
  · simp only [wP, P3.mul, P3.con]
  · simp only [wP, P3.mul, P3.con]; push_cast; ring

end CSTR3.KB
