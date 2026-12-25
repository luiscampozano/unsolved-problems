import CSTR3.Cone

/-!
# Checker of one case of a certificate

The network has reactions `rs 0, …, rs (n-1)` with constants `w a`.  Row `t` of the inequalities is `w t > 0` for `t < n`, then
`s_i A_i > 0` and `s_i B_i > 0`.  `J x i j a` is the coefficient of `w a` in `(l_i - 1)` times the entry `(i, j)` of the Jacobian matrix at the
state `(1,1,1)` (`x = 0`) or `l` (`x = 1`).
-/

namespace CSTR3.KB

open Finset

/-! ## The linear forms -/

def cn (c : Cx) (i : ℕ) : ℕ := match i with | 0 => c.1 | 1 => c.2.1 | _ => c.2.2
def dz (r : Rx) (i : ℕ) : ℤ := (cn r.2 i : ℤ) - cn r.1 i
def ev (i : ℕ) : Cx := match i with | 0 => (1, 0, 0) | 1 => (0, 1, 0) | _ => (0, 0, 1)
def cad (a b : Cx) : Cx := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def low (c : Cx) (j : ℕ) : Cx := match j with | 0 => (c.1 - 1, c.2.1, c.2.2) | 1 => (c.1, c.2.1 - 1, c.2.2) | _ => (c.1, c.2.1, c.2.2 - 1)

section
variable (p q r : ℝ)
def L3 (i : ℕ) : ℝ := match i with | 0 => p | 1 => q | _ => r
def mo (c : Cx) : ℝ := p ^ c.1 * q ^ c.2.1 * r ^ c.2.2
lemma mo_ev (i : ℕ) : mo p q r (ev i) = L3 p q r i := by
  match i with
  | 0 => simp [mo, ev, L3]
  | 1 => simp [mo, ev, L3]
  | _ + 2 => simp [mo, ev, L3]
lemma mo_cad (a b : Cx) : mo p q r (cad a b) = mo p q r a * mo p q r b := by simp only [mo, cad, pow_add]; ring

def hR (rs : ℕ → Rx) (s : ℕ → ℤ) (n t a : ℕ) : ℝ :=
  if t < n then (if t = a then 1 else 0)
  else if t < n + 3 then ((s (t - n) * dz (rs a) (t - n) : ℤ) : ℝ) * (mo p q r (rs a).1 - 1)
  else ((s (t - n - 3) * dz (rs a) (t - n - 3) : ℤ) : ℝ) * (mo p q r (rs a).1 - L3 p q r (t - n - 3))
/-- `∂(z^c)/∂z_j` at `(1,1,1)` or at `l`. -/
def dmR (x : ℕ) (c : Cx) (j : ℕ) : ℝ := cn c j * mo p q r (if x = 0 then (0, 0, 0) else low c j)
def jR (rs : ℕ → Rx) (x i j a : ℕ) : ℝ :=
  (dz (rs a) i : ℝ) * (dmR p q r x (rs a).1 j * (L3 p q r i - 1) - if i = j then mo p q r (rs a).1 - 1 else 0)
end

def hP (nn : ℕ) (rs : ℕ → Rx) (s : ℕ → ℤ) (n t a : ℕ) : P3 :=
  if t < n then (if t = a then P3.con 1 else P3.zero)
  else if t < n + 3 then (tP nn nn (s (t - n) * dz (rs a) (t - n), (rs a).1)).add (P3.con (-(s (t - n) * dz (rs a) (t - n))))
  else (tP nn nn (s (t - n - 3) * dz (rs a) (t - n - 3), (rs a).1)).add (tP nn nn (-(s (t - n - 3) * dz (rs a) (t - n - 3)), ev (t - n - 3)))
def jP (nn : ℕ) (rs : ℕ → Rx) (x i j a : ℕ) : P3 :=
  ((tP nn nn (dz (rs a) i * cn (rs a).1 j, cad (if x = 0 then (0, 0, 0) else low (rs a).1 j) (ev i))).add
    (tP nn nn (-(dz (rs a) i * cn (rs a).1 j), if x = 0 then (0, 0, 0) else low (rs a).1 j))).add
    (if i = j then (tP nn nn (-dz (rs a) i, (rs a).1)).add (P3.con (dz (rs a) i)) else P3.zero)

variable {nn : ℕ} {p q r : ℝ}

lemma rep_mo (z : ℤ) (c : Cx) : Rep nn nn p q r (tP nn nn (z, c)) (z * mo p q r c) := rep_tP (z, c)

lemma rep_hP (rs : ℕ → Rx) (s : ℕ → ℤ) (n t a : ℕ) : Rep nn nn p q r (hP nn rs s n t a) (hR p q r rs s n t a) := by
  unfold hP hR
  split
  · split
    · simpa using (Rep.con (n := nn) (m := nn) (p := p) (q := q) (r := r) 1)
    · exact Rep.zero
  · split
    · have := (rep_mo (nn := nn) (p := p) (q := q) (r := r) (s (t - n) * dz (rs a) (t - n)) (rs a).1).add (Rep.con (-(s (t - n) * dz (rs a) (t - n))))
      convert this using 1; push_cast; ring
    · have := (rep_mo (nn := nn) (p := p) (q := q) (r := r) (s (t - n - 3) * dz (rs a) (t - n - 3)) (rs a).1).add
        (rep_mo (-(s (t - n - 3) * dz (rs a) (t - n - 3))) (ev (t - n - 3)))
      convert this using 1; rw [mo_ev]; push_cast; ring

lemma rep_jP (rs : ℕ → Rx) (x i j a : ℕ) : Rep nn nn p q r (jP nn rs x i j a) (jR p q r rs x i j a) := by
  have h1 := (rep_mo (nn := nn) (p := p) (q := q) (r := r) (dz (rs a) i * cn (rs a).1 j) (cad (if x = 0 then (0, 0, 0) else low (rs a).1 j) (ev i))).add
    (rep_mo (-(dz (rs a) i * cn (rs a).1 j)) (if x = 0 then (0, 0, 0) else low (rs a).1 j))
  have h2 : Rep nn nn p q r (if i = j then (tP nn nn (-dz (rs a) i, (rs a).1)).add (P3.con (dz (rs a) i)) else P3.zero)
      (if i = j then -(dz (rs a) i : ℝ) * (mo p q r (rs a).1 - 1) else 0) := by
    split
    · have := (rep_mo (nn := nn) (p := p) (q := q) (r := r) (-dz (rs a) i) (rs a).1).add (Rep.con (dz (rs a) i))
      convert this using 1; push_cast; ring
    · exact Rep.zero
  have := h1.add h2
  unfold jP
  convert this using 1
  rw [mo_cad, mo_ev, jR, dmR]; push_cast
  rcases eq_or_ne i j with h | h
  · rw [if_pos h, if_pos h]; ring
  · rw [if_neg h, if_neg h]; ring

/-! ## Products of factors of known sign -/

/-- Digits: a coefficient and the indices of the factors. -/
def dI : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => fN n fun n => if n = 0 then [] else fN (n % 4096 - 1) fun i => i :: dI f (n / 4096)
def fv (gv lv : ℕ → ℝ) (c : ℕ) : ℝ := (c % 2 ^ 40 : ℕ) * ((dI 40 (c / 2 ^ 40)).map fun i => if i < 2048 then gv i else lv (i - 2048)).prod
def pL (gT lT : ℕ → P3) : List ℕ → P3
  | [] => P3.con 1
  | i :: L => (pL gT lT L).f fun A => mulf (if i < 2048 then gT i else lT (i - 2048)) A
def fP (gT lT : ℕ → P3) (c : ℕ) : P3 := mulf (P3.con (c % 2 ^ 40 : ℕ)) (pL gT lT (dI 40 (c / 2 ^ 40)))

section
variable {gT lT : ℕ → P3} {gv lv : ℕ → ℝ}
lemma rep_fP (hg : ∀ i, Rep nn nn p q r (gT i) (gv i)) (hl : ∀ i, Rep nn nn p q r (lT i) (lv i)) (c : ℕ) :
    Rep nn nn p q r (fP gT lT c) (fv gv lv c) := by
  have : ∀ L : List ℕ, Rep nn nn p q r (pL gT lT L) ((L.map fun i => if i < 2048 then gv i else lv (i - 2048)).prod) := by
    intro L
    induction L with
    | nil => simpa [pL] using (Rep.con (n := nn) (m := nn) (p := p) (q := q) (r := r) 1)
    | cons i L ih =>
      simp only [pL, P3.f_eq, mulf_eq, List.map_cons, List.prod_cons]
      refine Rep.mul ?_ ih
      split <;> [exact hg i; exact hl _]
  have h := (Rep.con (n := nn) (m := nn) (p := p) (q := q) (r := r) ((c % 2 ^ 40 : ℕ) : ℤ)).mul (this (dI 40 (c / 2 ^ 40)))
  unfold fP fv; rw [mulf_eq]
  convert h using 1
  push_cast; rfl

lemma fv_nonneg (hg : ∀ i, 0 ≤ gv i) (hl : ∀ i, 0 ≤ lv i) (c : ℕ) : 0 ≤ fv gv lv c := by
  refine mul_nonneg (by positivity) (List.prod_nonneg fun x hx => ?_)
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  split <;> [exact hg i; exact hl _]

/-- All its factors are strictly positive. -/
def str (gl : ℕ) (c : ℕ) : Bool := Nat.blt 0 (c % 2 ^ 40) && (dI 40 (c / 2 ^ 40)).all fun i => Nat.blt i 2048 && Nat.blt i gl
lemma fv_pos {gl : ℕ} (hg : ∀ i < gl, 0 < gv i) {c : ℕ} (h : str gl c = true) : 0 < fv gv lv c := by
  simp only [str, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at h
  refine mul_pos (by exact_mod_cast h.1) (List.prod_pos fun x hx => ?_)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  rw [if_pos (h.2 i hi).1]; exact hg i (h.2 i hi).2
end

/-! ## The checker -/

/-- Data of a case: rows with their multipliers `α` on both sides of the relation, and for each vector its two rows, its factor `μ` and its
entries; then the polarized coefficients, as products of factors of known sign. -/
structure LeafD where
  I : List (ℕ × ℕ)
  J : List (ℕ × ℕ)
  R : ℕ
  ij : List (ℕ × ℕ)
  mu : List ℕ
  g : List ℕ
  cub : List ℕ

def allB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, F => F k && allB k F
lemma allB_spec {F : ℕ → Bool} : ∀ {k : ℕ}, allB k F = true → ∀ i < k, F i = true
  | 0, _, i, hi => by omega
  | k + 1, h, i, hi => by
    simp only [allB, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
    · exact allB_spec h.2 i h1
    · exact h.1

def sLP {α : Type} (F : α → P3) : List α → P3
  | [] => P3.zero
  | x :: L => (sLP F L).f fun A => (F x).f fun B => B.add A
lemma rep_sLP {α : Type} {F : α → P3} {f : α → ℝ} : ∀ L : List α, (∀ x ∈ L, Rep nn nn p q r (F x) (f x)) →
    Rep nn nn p q r (sLP F L) (L.map f).sum
  | [], _ => by simpa [sLP] using (Rep.zero : Rep nn nn p q r _ _)
  | x :: L, h => by
    have := (h x (by simp)).add (rep_sLP L fun y hy => h y (by simp [hy]))
    simpa [sLP] using this

/-- Decode a list of terms (raw operations on literals, every field evaluated). -/
def dT : ℕ → ℕ → List Tm
  | 0, _ => []
  | f + 1, n => fN n fun n => Bool.rec
      (fN (Nat.mod (Nat.div n 2) 5192296858534827628530496329220096) fun c => fN (Nat.mod (Nat.div n 10384593717069655257060992658440192) 32) fun a =>
        fN (Nat.mod (Nat.div n 332306998946228968225951765070086144) 32) fun b => fN (Nat.mod (Nat.div n 10633823966279326983230456482242756608) 32) fun d =>
        (Bool.rec (Int.negOfNat c) (Int.ofNat c) (Nat.beq (Nat.mod n 2) 1), a, b, d) :: dT f (Nat.div n 340282366920938463463374607431768211456))
      [] (Nat.beq n 0)
def dc (c : ℕ) : List Tm := dT 1000 c

def ix3 (p q s : ℕ) : ℕ := s * (s + 1) * (s + 2) / 6 + q * (q + 1) / 2 + p

def symP (N X : ℕ → P3) (R p q s : ℕ) : P3 := sP 2 fun x => sP 3 fun j =>
  addf (addf (mulf (N (((x * R + p) * 3 + 0) * 3 + j)) (X (((x * R + q) * R + s) * 3 + j))) (mulf (N (((x * R + q) * 3 + 0) * 3 + j)) (X (((x * R + p) * R + s) * 3 + j))))
    (mulf (N (((x * R + s) * 3 + 0) * 3 + j)) (X (((x * R + p) * R + q) * 3 + j)))
def NP (n R : ℕ) (jT gT : ℕ → P3) (y : ℕ) : P3 :=
  sP n fun a => mulf (jT ((((y / 9 / R) * 3 + y / 3 % 3) * 3 + y % 3) * n + a)) (gT (y / 9 % R * n + a))
def X1 (R : ℕ) (N : ℕ → P3) (x q s j : ℕ) : P3 :=
  addf (mulf (N (((x * R + q) * 3 + 1) * 3 + (j + 1) % 3)) (N (((x * R + s) * 3 + 2) * 3 + (j + 2) % 3)))
    (mulf (N (((x * R + q) * 3 + 1) * 3 + (j + 2) % 3)) (N (((x * R + s) * 3 + 2) * 3 + (j + 1) % 3))).neg
def XP (R : ℕ) (N : ℕ → P3) (y : ℕ) : P3 :=
  addf (X1 R N (y / 3 / R / R) (y / 3 / R % R) (y / 3 % R) (y % 3)) (X1 R N (y / 3 / R / R) (y / 3 % R) (y / 3 / R % R) (y % 3))

def qP3 (R n : ℕ) (mT gT tT hT : ℕ → P3) (hi hj : ℕ → ℕ) (r a b : ℕ) : P3 :=
  addf (if r = b then tT a else P3.zero) (sP R fun p => mulf (mulf (mT p) (gT (p * n + r))) (mulf (hT (hi p * n + a)) (hT (hj p * n + b)))).neg

def chkL (nn n gl : ℕ) (σ : ℤ) (hT jT gT lT : ℕ → P3) (L : LeafD) : Bool :=
  (L.I.all fun x => Nat.blt x.1 (n + 6)) && (L.J.all fun x => Nat.blt x.1 (n + 6)) && (L.ij.all fun x => Nat.blt x.1 (n + 6) && Nat.blt x.2 (n + 6)) &&
  Nat.beq L.ij.length L.R && ((L.I.any fun x => str gl x.2) || (L.J.any fun x => str gl x.2)) &&
  wT (fun a => sLP (fun x : ℕ × ℕ => mulf (fP gT lT x.2) (hT (x.1 * n + a))) L.I) (fun tT =>
    allB n (fun a => (addf (tT a) (sLP (fun x : ℕ × ℕ => mulf (fP gT lT x.2) (hT (x.1 * n + a))) L.J).neg).f fun z => z.isZ nn nn) &&
    (L.J.isEmpty ||
      wT (fun i => fP gT lT (L.mu.getD i 0)) (fun mT => wT (fun i => lP nn nn (dc (L.g.getD i 0))) (fun vT =>
        allB n (fun r => allB n fun a => allB (a + 1) fun b =>
          (addf (qP3 L.R n mT vT tT hT (fun p => (L.ij.getD p (0, 0)).1) (fun p => (L.ij.getD p (0, 0)).2) r a b)
            (qP3 L.R n mT vT tT hT (fun p => (L.ij.getD p (0, 0)).1) (fun p => (L.ij.getD p (0, 0)).2) r b a)).f fun z => z.isZ nn nn) &&
        wT (NP n L.R jT vT) (fun N => wT (XP L.R N) (fun X =>
          allB L.R fun s => allB (s + 1) fun q => allB (q + 1) fun p =>
            (addf (mulf (P3.con σ) (symP N X L.R p q s)) (fP gT lT (L.cub.getD (ix3 p q s) 0)).neg).f fun z => z.isZ nn nn)
          (2 * L.R * L.R * 3) []) (2 * L.R * 9) []) (L.R * n) []) L.R [])) n []

end CSTR3.KB
