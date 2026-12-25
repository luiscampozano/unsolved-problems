import CSTR3.Kron
import CSTR3.Table

/-!
# Weights: a checker and its correctness

`dual`: if weights `wo i, wi i ≥ 0` make every reaction of `N` nonpositive at the ratios `l`, there are no two steady
states with ratio `l`.

`chkCert` checks, with integer arithmetic only, that given polynomial weights do so for **all** ratios
`l i = X^… Y^… Z^…` of a stratum, `X, Y, Z > 1`, and for all reactions of a set `S` (a bit mask over the table `rx`).
-/

namespace CSTR3

theorem dual {N : Finset Rx} {l wo wi s : Fin 3 → ℝ} (h1 : ∀ i, 0 ≤ wo i) (h2 : ∀ i, 0 ≤ wi i)
    (hs : ∀ i, 0 ≤ s i * (l i - 1)) (hp : ∃ i, 0 < s i * (l i - 1) ∧ (0 < wo i ∨ 0 < wi i))
    (hr : ∀ r ∈ N, ∑ i, s i * dl r i * (wo i * (mono l r.1 - 1) + wi i * (mono l r.1 - l i)) ≤ 0) : ¬ Two N l := by
  rintro ⟨K, u, d, hK, hu, hd, hA, hB⟩
  have e : ∑ i, s i * (wo i * sA N K l i + wi i * sB N K l i) =
      ∑ r ∈ N, K r * ∑ i, s i * dl r i * (wo i * (mono l r.1 - 1) + wi i * (mono l r.1 - l i)) := by
    simp only [sA, sB, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring
  have le : ∑ i, s i * (wo i * sA N K l i + wi i * sB N K l i) ≤ 0 := by
    rw [e]; exact Finset.sum_nonpos fun r h => mul_nonpos_of_nonneg_of_nonpos (hK r h).le (hr r h)
  have e2 : ∀ i, s i * (wo i * sA N K l i + wi i * sB N K l i) = s i * (l i - 1) * (wo i * d i + wi i * u i) := by
    intro i; rw [hA, hB]; ring
  have nn : ∀ i, 0 ≤ s i * (wo i * sA N K l i + wi i * sB N K l i) := fun i => by
    rw [e2]; exact mul_nonneg (hs i) (add_nonneg (mul_nonneg (h1 i) (hd i).le) (mul_nonneg (h2 i) (hu i).le))
  obtain ⟨i, hi, hw⟩ := hp
  have : 0 < s i * (wo i * sA N K l i + wi i * sB N K l i) := by
    rw [e2]; refine mul_pos hi ?_
    rcases hw with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hd i)) (mul_nonneg (h2 i) (hu i).le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (h1 i) (hd i).le) (mul_pos h (hu i))
  exact absurd le (not_le.2 (Finset.sum_pos' (fun i _ => nn i) ⟨i, Finset.mem_univ i, this⟩))

/-! ## Data of a stratum -/

abbrev Ex := ℕ × ℕ × ℕ

/-- A stratum of the space of ratios: `l i · m(o) = m(e i)`, `m(a,b,c) = X^a Y^b Z^c`, `X, Y, Z > 1`.
`s i` is `1, 2, 0` when `l i > 1, < 1, = 1`.  The other fields are bounds for the checker. -/
structure Str where
  o : Ex
  e : Fin 3 → Ex
  s : Fin 3 → ℕ
  n : ℕ
  m : ℕ
  D : Ex
  F : Ex
  Mw : ℕ
  Mt : ℕ
  mask : ℕ

def Ex.le (a b : Ex) : Prop := a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2
instance (a b : Ex) : Decidable (Ex.le a b) := by unfold Ex.le; infer_instance

/-- Exponents of `m(o) · l^c`. -/
def Str.te (st : Str) (c : Cx) : Ex :=
  (st.o.1 + (c.1 * (st.e 0).1 + c.2.1 * (st.e 1).1 + c.2.2 * (st.e 2).1) - size c * st.o.1,
   st.o.2.1 + (c.1 * (st.e 0).2.1 + c.2.1 * (st.e 1).2.1 + c.2.2 * (st.e 2).2.1) - size c * st.o.2.1,
   st.o.2.2 + (c.1 * (st.e 0).2.2 + c.2.1 * (st.e 1).2.2 + c.2.2 * (st.e 2).2.2) - size c * st.o.2.2)

def ExOK (st : Str) (x : Ex) : Prop := Ex.le x st.F ∧ 2 ^ (x.1 + x.2.1 + x.2.2) ≤ st.Mt
instance (st : Str) (x : Ex) : Decidable (ExOK st x) := by unfold ExOK; infer_instance

/-- Conditions on the data of a stratum. -/
def Str.OK (st : Str) : Prop :=
  ExOK st st.o ∧ (∀ i, ExOK st (st.e i)) ∧
  (∀ i, (st.s i = 1 ∧ Ex.le st.o (st.e i) ∧ st.o ≠ st.e i) ∨ (st.s i = 2 ∧ Ex.le (st.e i) st.o ∧ st.o ≠ st.e i) ∨
    (st.s i = 0 ∧ st.o = st.e i)) ∧
  (∀ a ∈ srcs, ExOK st (st.te a.1) ∧
    size a.1 * st.o.1 ≤ st.o.1 + (a.1.1 * (st.e 0).1 + a.1.2.1 * (st.e 1).1 + a.1.2.2 * (st.e 2).1) ∧
    size a.1 * st.o.2.1 ≤ st.o.2.1 + (a.1.1 * (st.e 0).2.1 + a.1.2.1 * (st.e 1).2.1 + a.1.2.2 * (st.e 2).2.1) ∧
    size a.1 * st.o.2.2 ≤ st.o.2.2 + (a.1.1 * (st.e 0).2.2 + a.1.2.1 * (st.e 1).2.2 + a.1.2.2 * (st.e 2).2.2)) ∧
  st.D.1 + st.F.1 < st.n ∧ st.D.2.1 + st.F.2.1 < st.m ∧ 48 * (st.Mw * st.Mt) < 2 ^ 63 ∧ 0 < st.Mt ∧
  IsMask (st.n * (st.m * (st.D.2.2 + st.F.2.2 + 1))) st.mask

instance (E w : ℕ) : Decidable (IsMask E w) := by unfold IsMask; infer_instance
instance (st : Str) : Decidable st.OK := by unfold Str.OK; infer_instance

/-! ## The checker -/

/-- `k n`, evaluating `n` first. -/
def fN {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun m _ => k (m + 1)) n
lemma fN_eq {α : Type} (n : ℕ) (k : ℕ → α) : fN n k = k n := by cases n <;> rfl

/-- Packed value of `X^a Y^b Z^c`. -/
def pw (n m : ℕ) (x : Ex) : ℕ := (1 + Bs) ^ x.1 * (1 + Bs ^ n) ^ x.2.1 * (1 + Bs ^ (n * m)) ^ x.2.2

/-- Terms of a weight: sign (`0` is minus), coefficient, exponents. -/
abbrev Wt := List (ℕ × ℕ × Ex)

def dec : ℕ → ℕ → Wt
  | 0, _ => []
  | f + 1, n => fN n fun n => if n = 0 then [] else
      (n % 2, n / 2 % 65536, n / 131072 % 32, n / 4194304 % 32, n / 134217728 % 32) :: dec f (n / 4294967296)

def pos (n m : ℕ) : Wt → ℕ | [] => 0 | t :: L => (if t.1 = 0 then 0 else t.2.1 * pw n m t.2.2) + pos n m L
def neg (n m : ℕ) : Wt → ℕ | [] => 0 | t :: L => (if t.1 = 0 then t.2.1 * pw n m t.2.2 else 0) + neg n m L
def nrm : Wt → ℕ | [] => 0 | t :: L => t.2.1 * 2 ^ (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) + nrm L

def okW (st : Str) (w : Wt) : Prop :=
  neg st.n st.m w ≤ pos st.n st.m w ∧ (pos st.n st.m w - neg st.n st.m w) &&& st.mask = 0 ∧
    (∀ t ∈ w, Ex.le t.2.2 st.D) ∧ nrm w ≤ st.Mw
instance (st : Str) (w : Wt) : Decidable (okW st w) := by unfold okW; infer_instance

def sel (s x y : ℕ) : ℕ := match s with | 0 => 0 | 1 => x | _ => y

def chkR (mask : ℕ) (x0 y0 x1 y1 x2 y2 : ℕ) (a b : Cx) : Bool :=
  fN (a.1 * x0 + b.1 * y0 + (a.2.1 * x1 + b.2.1 * y1) + (a.2.2 * x2 + b.2.2 * y2)) fun A =>
  fN (b.1 * x0 + a.1 * y0 + (b.2.1 * x1 + a.2.1 * y1) + (b.2.2 * x2 + a.2.2 * y2)) fun B =>
  Nat.ble B A && Nat.beq ((A - B) &&& mask) 0

def chkA (st : Str) (S o0 i0 o1 i1 o2 i2 U L0 L1 L2 : ℕ) : Bool :=
  fN (o0 * U + i0 * L0) fun b0 => fN (o1 * U + i1 * L1) fun b1 => fN (o2 * U + i2 * L2) fun b2 =>
  srcs.all fun a => fN (pw st.n st.m (st.te a.1)) fun T =>
    fN ((o0 + i0) * T) fun a0 => fN ((o1 + i1) * T) fun a1 => fN ((o2 + i2) * T) fun a2 =>
    a.2.all fun t => !S.testBit t.1 ||
      chkR st.mask (sel (st.s 0) a0 b0) (sel (st.s 0) b0 a0) (sel (st.s 1) a1 b1) (sel (st.s 1) b1 a1)
        (sel (st.s 2) a2 b2) (sel (st.s 2) b2 a2) a.1 t.2

def vl (st : Str) (w : Wt) : ℕ := pos st.n st.m w - neg st.n st.m w

/-- Weights of a certificate, as decoded terms: outflow and inflow of each species. -/
structure Cert where
  S : ℕ
  wo : Fin 3 → ℕ
  wi : Fin 3 → ℕ

def Cert.o (c : Cert) (i : Fin 3) : Wt := dec 100 (c.wo i)
def Cert.i (c : Cert) (i : Fin 3) : Wt := dec 100 (c.wi i)

def chkN (st : Str) (o0 i0 o1 i1 o2 i2 : ℕ) : Bool :=
  (!(st.s 0 == 0) && !(o0 == 0 && i0 == 0)) || (!(st.s 1 == 0) && !(o1 == 0 && i1 == 0)) ||
    (!(st.s 2 == 0) && !(o2 == 0 && i2 == 0))

def chkCert (st : Str) (c : Cert) : Bool :=
  decide (∀ i, okW st (c.o i) ∧ okW st (c.i i)) &&
  (fN (vl st (c.o 0)) fun o0 => fN (vl st (c.i 0)) fun i0 => fN (vl st (c.o 1)) fun o1 => fN (vl st (c.i 1)) fun i1 =>
   fN (vl st (c.o 2)) fun o2 => fN (vl st (c.i 2)) fun i2 =>
   chkN st o0 i0 o1 i1 o2 i2 &&
   chkA st c.S o0 i0 o1 i1 o2 i2 (pw st.n st.m st.o) (pw st.n st.m (st.e 0)) (pw st.n st.m (st.e 1)) (pw st.n st.m (st.e 2)))

/-! ## Correctness -/

/-- Real value of `X^a Y^b Z^c`. -/
def rm (X Y Z : ℝ) (x : Ex) : ℝ := X ^ x.1 * Y ^ x.2.1 * Z ^ x.2.2

variable {n m : ℕ} {p q r : ℝ}

lemma rp_pw (x : Ex) : Rp n m p q r x.1 x.2.1 x.2.2 (2 ^ (x.1 + x.2.1 + x.2.2)) (pw n m x : ℕ) (rm (1 + p) (1 + q) (1 + r) x) := by
  have h := ((Rp.onep (n := n) (m := m) (p := p) (q := q) (r := r)).pow x.1).mul (Rp.oneq.pow x.2.1) |>.mul (Rp.oner.pow x.2.2)
  have h' := h.mono (a' := x.1) (b' := x.2.1) (c' := x.2.2) (M' := 2 ^ (x.1 + x.2.1 + x.2.2)) (by simp) (by simp) (by simp)
    (by rw [pow_add, pow_add])
  have e : ((pw n m x : ℕ) : ℤ) = ((1 + Bs : ℕ) : ℤ) ^ x.1 * ((1 + Bs ^ n : ℕ) : ℤ) ^ x.2.1 * ((1 + Bs ^ (n * m) : ℕ) : ℤ) ^ x.2.2 := by
    simp only [pw, Nat.cast_mul, Nat.cast_pow]
  rw [e]; exact h'

/-- Real value of a weight. -/
def wv (X Y Z : ℝ) : Wt → ℝ | [] => 0 | t :: L => (if t.1 = 0 then -1 else 1) * (t.2.1 * rm X Y Z t.2.2) + wv X Y Z L

lemma rp_wt (D : Ex) : ∀ w : Wt, (∀ t ∈ w, Ex.le t.2.2 D) →
    Rp n m p q r D.1 D.2.1 D.2.2 (nrm w) ((pos n m w : ℤ) - neg n m w) (wv (1 + p) (1 + q) (1 + r) w) := by
  intro w
  induction w with
  | nil => intro _; simpa [nrm, pos, neg, wv] using (Rp.zero : Rp n m p q r D.1 D.2.1 D.2.2 0 0 0)
  | cons t L ih =>
    intro h
    have ht := h t (by simp)
    have h1 := (((Rp.nat t.2.1 : Rp n m p q r 0 0 0 _ _ _).mul (rp_pw t.2.2)).mono (a' := D.1) (b' := D.2.1) (c' := D.2.2)
      (by simpa using ht.1) (by simpa using ht.2.1) (by simpa using ht.2.2) le_rfl)
    have h2 := ih fun s hs => h s (by simp [hs])
    by_cases h0 : t.1 = 0
    · have := h1.neg.add h2
      simp only [nrm, pos, neg, wv, h0, if_true]
      convert this using 1 <;> push_cast <;> ring
    · have := h1.add h2
      simp only [nrm, pos, neg, wv, h0, if_false]
      convert this using 1 <;> push_cast <;> ring

lemma Rp.smul {a b c M : ℕ} {k v : _} (x : ℕ) (hx : x ≤ 2) (h : Rp n m p q r a b c M k v) :
    Rp n m p q r a b c (2 * M) (x * k) (x * v) := by
  have := (Rp.nat x : Rp n m p q r 0 0 0 _ _ _).mul h
  exact this.mono (by simp) (by simp) (by simp) (Nat.mul_le_mul_right _ hx)

lemma rm_pos {X Y Z : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (x : Ex) : 0 < rm X Y Z x := by unfold rm; positivity

lemma rm_add {X Y Z : ℝ} (x y : Ex) : rm X Y Z (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2) = rm X Y Z x * rm X Y Z y := by
  simp only [rm, pow_add]; ring

lemma rm_lt {X Y Z : ℝ} (hX : 1 < X) (hY : 1 < Y) (hZ : 1 < Z) {x y : Ex} (h : Ex.le x y) (hne : x ≠ y) :
    rm X Y Z x < rm X Y Z y := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h3
  have hy : y = (x.1 + (a, b, c).1, x.2.1 + (a, b, c).2.1, x.2.2 + (a, b, c).2.2) := Prod.ext ha (Prod.ext hb hc)
  have p1 := rm_pos (by linarith : 0 < X) (by linarith : 0 < Y) (by linarith : 0 < Z) x
  have g : 1 < rm X Y Z (a, b, c) := by
    have x1 := one_le_pow₀ hX.le (n := a)
    have x2 := one_le_pow₀ hY.le (n := b)
    have x3 := one_le_pow₀ hZ.le (n := c)
    have x12 := one_le_mul_of_one_le_of_one_le x1 x2
    by_cases a0 : a = 0
    · by_cases b0 : b = 0
      · by_cases c0 : c = 0
        · subst a0 b0 c0; exact absurd (by rw [hy]; simp) hne
        · exact lt_of_lt_of_le (one_lt_pow₀ hZ c0) (le_mul_of_one_le_left (by positivity) x12)
      · exact one_lt_mul_of_lt_of_le (lt_of_lt_of_le (one_lt_pow₀ hY b0) (le_mul_of_one_le_left (by positivity) x1)) x3
    · exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le (one_lt_pow₀ hX a0) x2) x3
  rw [hy, rm_add]; exact lt_mul_of_one_lt_right p1 g

def sg (s : ℕ) : ℝ := match s with | 0 => 0 | 1 => 1 | _ => -1

lemma te_val {st : Str} {X Y Z : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) {l : Fin 3 → ℝ}
    (hl : ∀ i, l i * rm X Y Z st.o = rm X Y Z (st.e i)) {c : Cx}
    (h : size c * st.o.1 ≤ st.o.1 + (c.1 * (st.e 0).1 + c.2.1 * (st.e 1).1 + c.2.2 * (st.e 2).1) ∧
      size c * st.o.2.1 ≤ st.o.2.1 + (c.1 * (st.e 0).2.1 + c.2.1 * (st.e 1).2.1 + c.2.2 * (st.e 2).2.1) ∧
      size c * st.o.2.2 ≤ st.o.2.2 + (c.1 * (st.e 0).2.2 + c.2.1 * (st.e 1).2.2 + c.2.2 * (st.e 2).2.2)) :
    rm X Y Z (st.te c) = mono l c * rm X Y Z st.o := by
  have hU := rm_pos hX hY hZ st.o
  have e1 : rm X Y Z (st.te c) * rm X Y Z st.o ^ size c =
      rm X Y Z st.o * (rm X Y Z (st.e 0) ^ c.1 * rm X Y Z (st.e 1) ^ c.2.1 * rm X Y Z (st.e 2) ^ c.2.2) := by
    simp only [rm, mul_pow, ← pow_mul]
    have a1 := Nat.sub_add_cancel h.1
    have a2 := Nat.sub_add_cancel h.2.1
    have a3 := Nat.sub_add_cancel h.2.2
    have b1 : X ^ (st.te c).1 * X ^ (st.o.1 * size c) = X ^ (st.o.1 + (c.1 * (st.e 0).1 + c.2.1 * (st.e 1).1 + c.2.2 * (st.e 2).1)) := by
      rw [← pow_add]; congr 1; rw [Nat.mul_comm st.o.1]; exact a1
    have b2 : Y ^ (st.te c).2.1 * Y ^ (st.o.2.1 * size c) = Y ^ (st.o.2.1 + (c.1 * (st.e 0).2.1 + c.2.1 * (st.e 1).2.1 + c.2.2 * (st.e 2).2.1)) := by
      rw [← pow_add]; congr 1; rw [Nat.mul_comm st.o.2.1]; exact a2
    have b3 : Z ^ (st.te c).2.2 * Z ^ (st.o.2.2 * size c) = Z ^ (st.o.2.2 + (c.1 * (st.e 0).2.2 + c.2.1 * (st.e 1).2.2 + c.2.2 * (st.e 2).2.2)) := by
      rw [← pow_add]; congr 1; rw [Nat.mul_comm st.o.2.2]; exact a3
    rw [show X ^ (st.te c).1 * Y ^ (st.te c).2.1 * Z ^ (st.te c).2.2 *
      (X ^ (st.o.1 * size c) * Y ^ (st.o.2.1 * size c) * Z ^ (st.o.2.2 * size c)) =
      (X ^ (st.te c).1 * X ^ (st.o.1 * size c)) * (Y ^ (st.te c).2.1 * Y ^ (st.o.2.1 * size c)) *
      (Z ^ (st.te c).2.2 * Z ^ (st.o.2.2 * size c)) by ring, b1, b2, b3]
    simp only [pow_add, Nat.mul_comm (c.1), Nat.mul_comm (c.2.1), Nat.mul_comm (c.2.2)]
    ring
  rw [← hl, ← hl, ← hl] at e1
  have e2 : (l 0 * rm X Y Z st.o) ^ c.1 * (l 1 * rm X Y Z st.o) ^ c.2.1 * (l 2 * rm X Y Z st.o) ^ c.2.2 =
      mono l c * rm X Y Z st.o ^ size c := by
    simp only [mono, Fin.prod_univ_three, co, size, mul_pow, pow_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [e2] at e1
  exact mul_right_cancel₀ (pow_pos hU (size c)).ne' (by rw [e1]; ring)

end CSTR3
