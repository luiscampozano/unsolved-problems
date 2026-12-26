import CSTR3.MidKr
import CSTR3.Cone

/-!
# Expressions, their packed values and their real values

`E.pk` evaluates an expression with packed polynomials and `E.ev` with real numbers; `pk_rep` says that the first represents the second.
-/

namespace CSTR3.Mid

open KB (fZ fZ_eq mx mx_l mx_r)

structure P where
  k : ℤ
  M : ℕ
  D : Ex

namespace P
def mxE (x y : Ex) : Ex := ⟨mx x.a y.a, mx x.b y.b, mx x.c y.c, mx x.d y.d, mx x.e y.e, mx x.f y.f⟩
def add (x y : P) : P := ⟨x.k + y.k, x.M + y.M, mxE x.D y.D⟩
def mul (x y : P) : P := ⟨x.k * y.k, x.M * y.M, x.D.add y.D⟩
def neg (x : P) : P := ⟨-x.k, x.M, x.D⟩
def zero : P := ⟨0, 0, Ex.zero⟩
/-- `κ x`, evaluating `x` first. -/
def f {α : Type} (x : P) (κ : P → α) : α := match x with
  | ⟨z, M, ⟨a, b, c, d, e, f⟩⟩ => fZ z fun z => fN M fun M => fN a fun a => fN b fun b => fN c fun c => fN d fun d => fN e fun e => fN f fun f =>
      κ ⟨z, M, ⟨a, b, c, d, e, f⟩⟩
@[simp] lemma f_eq {α : Type} (x : P) (κ : P → α) : x.f κ = κ x := by simp [P.f, fZ_eq, fN_eq]
end P

variable {g : Rad} {z : ℕ → ℝ} {x y : P} {v w : ℝ}

def Rep (g : Rad) (z : ℕ → ℝ) (x : P) (v : ℝ) : Prop := Rp g z x.D x.M x.k v

lemma le_mxl (x y : Ex) : x.le (P.mxE x y) := ⟨mx_l _ _, mx_l _ _, mx_l _ _, mx_l _ _, mx_l _ _, mx_l _ _⟩
lemma le_mxr (x y : Ex) : y.le (P.mxE x y) := ⟨mx_r _ _, mx_r _ _, mx_r _ _, mx_r _ _, mx_r _ _, mx_r _ _⟩
lemma Rep.add (h : Rep g z x v) (h' : Rep g z y w) : Rep g z (x.add y) (v + w) :=
  (Rp.mono h (le_mxl _ _) le_rfl).add (Rp.mono h' (le_mxr _ _) le_rfl)
lemma Rep.mul (h : Rep g z x v) (h' : Rep g z y w) : Rep g z (x.mul y) (v * w) := Rp.mul h h'
lemma Rep.neg (h : Rep g z x v) : Rep g z x.neg (-v) := Rp.neg h
lemma Rep.zero : Rep g z P.zero 0 := Rp.zero

/-- One term. -/
def tP (g : Rad) (t : Tm) : P := ⟨t.1 * (g.B : ℤ) ^ ix g t.2, t.1.natAbs, t.2⟩
lemma rep_tP (t : Tm) : Rep g z (tP g t) (t.1 * mv z t.2) := Rp.term t

/-- Terms with natural coefficients in the first three variables. -/
abbrev T3 := ℕ × ℕ × ℕ × ℕ
def T3.tm (t : T3) : Tm := (Int.ofNat t.1, ⟨t.2.1, t.2.2.1, t.2.2.2, 0, 0, 0⟩)
def pv (z : ℕ → ℝ) (L : List T3) : ℝ := (L.map fun t => (t.1 : ℝ) * (z 0 ^ t.2.1 * z 1 ^ t.2.2.1 * z 2 ^ t.2.2.2)).sum
def lP (g : Rad) : List T3 → P
  | [] => P.zero
  | t :: L => (lP g L).f fun A => (tP g t.tm).f fun B => B.add A
lemma rep_lP : ∀ L : List T3, Rep g z (lP g L) (pv z L)
  | [] => by simpa [lP, pv] using (Rep.zero : Rep g z _ _)
  | t :: L => by
    have := (rep_tP (g := g) (z := z) t.tm).add (rep_lP L)
    simpa [lP, pv, T3.tm, mv] using this
lemma pv_nonneg (hz : ∀ i, 0 ≤ z i) (L : List T3) : 0 ≤ pv z L := by
  refine List.sum_nonneg fun a ha => ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 ha
  have := hz 0; have := hz 1; have := hz 2; positivity
/-- Some coefficient is not zero. -/
def posL (L : List T3) : Bool := L.any fun t => Nat.blt 0 t.1
lemma pv_pos (hz : ∀ i, 0 < z i) {L : List T3} (h : posL L = true) : 0 < pv z L := by
  induction L with
  | nil => simp [posL] at h
  | cons t L ih =>
    have h0 := pv_nonneg (fun i => (hz i).le) L
    have := hz 0; have := hz 1; have := hz 2
    simp only [posL, List.any_cons, Bool.or_eq_true, Nat.blt_eq] at h
    have e : pv z (t :: L) = (t.1 : ℝ) * (z 0 ^ t.2.1 * z 1 ^ t.2.2.1 * z 2 ^ t.2.2.2) + pv z L := by simp [pv]
    rw [e]
    rcases h with h | h
    · have : (0 : ℝ) < t.1 := by exact_mod_cast h
      positivity
    · have := ih h; positivity

/-! ## Expressions -/

inductive E where
  | v (i : ℕ)
  | c (z : ℤ)
  | add (a b : E)
  | mul (a b : E)

def E.ev (w : ℕ → ℝ) : E → ℝ
  | .v i => w i
  | .c z => z
  | .add a b => a.ev w + b.ev w
  | .mul a b => a.ev w * b.ev w

def E.pk (t : ℕ → P) : E → P
  | .v i => t i
  | .c z => ⟨z, z.natAbs, Ex.zero⟩
  | .add a b => (a.pk t).f fun x => (b.pk t).f fun y => x.add y
  | .mul a b => (a.pk t).f fun x => (b.pk t).f fun y => x.mul y

lemma rep_c (n : ℤ) : Rep g z ⟨n, n.natAbs, Ex.zero⟩ n := by
  have := rep_tP (g := g) (z := z) (n, Ex.zero); simpa [tP, ix, mv, Ex.zero] using this

theorem pk_rep {t : ℕ → P} {w : ℕ → ℝ} (h : ∀ i, Rep g z (t i) (w i)) : ∀ e : E, Rep g z (e.pk t) (e.ev w)
  | .v i => h i
  | .c n => rep_c n
  | .add a b => by simpa [E.pk, E.ev] using (pk_rep h a).add (pk_rep h b)
  | .mul a b => by simpa [E.pk, E.ev] using (pk_rep h a).mul (pk_rep h b)

/-- `Σ_{a<n} F a`. -/
def E.s : ℕ → (ℕ → E) → E
  | 0, _ => .c 0
  | k + 1, F => .add (E.s k F) (F k)
@[simp] lemma ev_s (w : ℕ → ℝ) (F : ℕ → E) : ∀ n, (E.s n F).ev w = ∑ a ∈ Finset.range n, (F a).ev w
  | 0 => by simp [E.s, E.ev]
  | n + 1 => by simp [E.s, E.ev, ev_s w F n, Finset.sum_range_succ]

/-- `D3` of `Cone.lean`, with expressions. -/
def E.d3 (N : ℕ → ℕ → ℕ → E) (p q s : ℕ) : E :=
  .add (.add (.mul (N p 0 0) (.add (.mul (N q 1 1) (N s 2 2)) (.mul (.c (-1)) (.mul (N q 1 2) (N s 2 1)))))
    (.mul (N p 0 1) (.add (.mul (N q 1 2) (N s 2 0)) (.mul (.c (-1)) (.mul (N q 1 0) (N s 2 2))))))
    (.mul (N p 0 2) (.add (.mul (N q 1 0) (N s 2 1)) (.mul (.c (-1)) (.mul (N q 1 1) (N s 2 0)))))
lemma ev_d3 (w : ℕ → ℝ) (N : ℕ → ℕ → ℕ → E) (p q s : ℕ) : (E.d3 N p q s).ev w = KB.D3 (fun a i j => (N a i j).ev w) p q s := by
  simp only [E.d3, E.ev, KB.D3]; push_cast; ring

/-! ## Tables -/

def gt (l : List P) : ℕ → P := List.rec (fun _ => P.zero) (fun x _ ih i => Nat.rec x (fun j _ => ih j) i) l
lemma gt_eq (l : List P) (i : ℕ) : gt l i = l.getD i P.zero := by
  induction l generalizing i with
  | nil => simp [gt]
  | cons x l ih => cases i with
    | zero => simp [gt]
    | succ i => simpa [gt] using ih i

/-- The values of a list of expressions, evaluated once. -/
def tab {α : Type} (t : ℕ → P) (κ : List P → α) : List E → α
  | [] => κ []
  | e :: L => (e.pk t).f fun x => tab t (fun l => κ (x :: l)) L
lemma tab_eq {α : Type} (t : ℕ → P) : ∀ (L : List E) (κ : List P → α), tab t κ L = κ (L.map (E.pk t))
  | [], κ => by simp [tab]
  | e :: L, κ => by simp [tab, tab_eq t L]

/-- Real values of the list; zero outside. -/
def rtab (w : ℕ → ℝ) (L : List E) (i : ℕ) : ℝ := (L.getD i (.c 0)).ev w
lemma rep_tab {t : ℕ → P} {w : ℕ → ℝ} (h : ∀ i, Rep g z (t i) (w i)) (L : List E) (i : ℕ) : Rep g z (gt (L.map (E.pk t)) i) (rtab w L i) := by
  rw [gt_eq, rtab]
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map]; exact pk_rep h _
  · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (by simpa using hi)]
    simpa [E.ev] using (Rep.zero : Rep g z _ _)

/-! ## The test -/

def mkM (b E : ℕ) : ℕ := 2 ^ b * ((2 ^ (b + 1)) ^ E - 1) / (2 ^ (b + 1) - 1)

def P.nn (g : Rad) (x : P) : Bool := (match x.k with
    | .ofNat n => fN (g.size x.D.f) fun E => fN (mkM g.bit E) fun w =>
        Nat.beq (w * (2 ^ (g.bit + 1) - 1)) (2 ^ g.bit * ((2 ^ (g.bit + 1)) ^ E - 1)) && Nat.beq (n &&& w) 0
    | .negSucc _ => false) && Nat.blt x.D.a g.a && Nat.blt x.D.b g.b && Nat.blt x.D.c g.c && Nat.blt x.D.d g.d && Nat.blt x.D.e g.e &&
      Nat.blt x.M (2 ^ g.bit)

lemma nn_sound (h : x.nn g = true) (hx : Rep g z x v) (hz : ∀ i, 0 ≤ z i) : 0 ≤ v := by
  obtain ⟨k, M, D⟩ := x
  simp only [P.nn, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  cases k with
  | negSucc n => simp at h0
  | ofNat n =>
    simp only [fN_eq, Bool.and_eq_true, Nat.beq_eq] at h0
    exact Rp.sign (k := n) hx ⟨h1, h2, h3, h4, h5⟩ h6 (small_of_land h0.1 h0.2) hz

/-- The six variables. -/
def var (g : Rad) (i : ℕ) : P := match i with
  | 0 => tP g (1, ⟨1, 0, 0, 0, 0, 0⟩)
  | 1 => tP g (1, ⟨0, 1, 0, 0, 0, 0⟩)
  | 2 => tP g (1, ⟨0, 0, 1, 0, 0, 0⟩)
  | 3 => tP g (1, ⟨0, 0, 0, 1, 0, 0⟩)
  | 4 => tP g (1, ⟨0, 0, 0, 0, 1, 0⟩)
  | 5 => tP g (1, ⟨0, 0, 0, 0, 0, 1⟩)
  | _ => P.zero
lemma rep_var (h6 : ∀ i, z (i + 6) = 0) (i : ℕ) : Rep g z (var g i) (z i) := by
  rcases i with _ | _ | _ | _ | _ | _ | i
  · simpa [mv, var] using rep_tP (g := g) (z := z) (1, ⟨1, 0, 0, 0, 0, 0⟩)
  · simpa [mv, var] using rep_tP (g := g) (z := z) (1, ⟨0, 1, 0, 0, 0, 0⟩)
  · simpa [mv, var] using rep_tP (g := g) (z := z) (1, ⟨0, 0, 1, 0, 0, 0⟩)
  · simpa [mv, var] using rep_tP (g := g) (z := z) (1, ⟨0, 0, 0, 1, 0, 0⟩)
  · simpa [mv, var] using rep_tP (g := g) (z := z) (1, ⟨0, 0, 0, 0, 1, 0⟩)
  · simpa [mv, var] using rep_tP (g := g) (z := z) (1, ⟨0, 0, 0, 0, 0, 1⟩)
  · rw [h6]; exact Rep.zero

end CSTR3.Mid
