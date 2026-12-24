import Bistab.Inherit
import Bistab.Tables

/-!
# Exact check of a rational witness, and its transfer to the real numbers
-/

namespace Bistab

/-- A rational witness with equal outflow constants; `r` is the position of a reaction with nonzero weight. -/
structure Wit where
  k : List ℚ
  u1 : ℚ
  u2 : ℚ
  d : ℚ
  x : ℚ
  y : ℚ
  X : ℚ
  Y : ℚ
  r : ℕ

/-- Rate constants as a function of the reaction. -/
def kOf (rx : List Rx) (k : List ℚ) (e : Rx) : ℚ := k.getD (rx.idxOf e) 1

instance (rx : List Rx) (k : Rx → ℚ) (u1 u2 d1 d2 x y : ℚ) : Decidable (Stable rx k u1 u2 d1 d2 x y) := by
  unfold Stable; infer_instance

/-- Everything a witness must satisfy, over `ℚ`. -/
def Wit.good (rx : List Rx) (w : Wit) : Prop :=
  (∀ e ∈ rx, 0 < kOf rx w.k e) ∧ 0 < w.u1 ∧ 0 < w.u2 ∧ 0 < w.d ∧ w.x ≠ w.X ∧ rx.getD w.r ((0, 0), (0, 0)) ∈ rx ∧
    ed w.x w.y w.X w.Y (rx.getD w.r ((0, 0), (0, 0))) ≠ 0 ∧
    Stable rx (kOf rx w.k) w.u1 w.u2 w.d w.d w.x w.y ∧ Stable rx (kOf rx w.k) w.u1 w.u2 w.d w.d w.X w.Y

instance (rx : List Rx) (w : Wit) : Decidable (w.good rx) := by unfold Wit.good; infer_instance

def Wit.ok (rx : List Rx) (w : Wit) : Bool := decide (w.good rx)

lemma tot_cast (rx : List Rx) (k : Rx → ℚ) (φ : ℕ × ℕ → ℚ) (γ : Rx → ℚ) :
    ((tot rx k φ γ : ℚ) : ℝ) = tot rx (fun e => (k e : ℝ)) (fun a => (φ a : ℝ)) fun e => (γ e : ℝ) := by
  induction rx with
  | nil => simp [tot]
  | cons e rx ih =>
    simp only [tot, List.map_cons, List.sum_cons] at ih ⊢
    push_cast; rw [ih]

lemma g1_cast : (fun e => ((g1 e : ℚ) : ℝ)) = g1 := by funext e; simp [g1]
lemma g2_cast : (fun e => ((g2 e : ℚ) : ℝ)) = g2 := by funext e; simp [g2]
lemma mo_cast (x y : ℚ) : (fun a => ((mo x y a : ℚ) : ℝ)) = mo (x : ℝ) (y : ℝ) := by funext a; simp [mo]
lemma mox_cast (x y : ℚ) : (fun a => ((mox x y a : ℚ) : ℝ)) = mox (x : ℝ) (y : ℝ) := by funext a; simp [mox]
lemma moy_cast (x y : ℚ) : (fun a => ((moy x y a : ℚ) : ℝ)) = moy (x : ℝ) (y : ℝ) := by funext a; simp [moy]

lemma Stable.cast {rx : List Rx} {k : Rx → ℚ} {u1 u2 d1 d2 x y : ℚ} (h : Stable rx k u1 u2 d1 d2 x y) :
    Stable rx (fun e => (k e : ℝ)) (u1 : ℝ) u2 d1 d2 x y := by
  obtain ⟨hx, hy, e1, e2, ht, hd⟩ := h
  have T := tot_cast rx k
  have a1 := T (mo x y) g1; have a2 := T (mo x y) g2
  have b1 := T (mox x y) g1; have b2 := T (mox x y) g2
  have c1 := T (moy x y) g1; have c2 := T (moy x y) g2
  rw [mo_cast, g1_cast] at a1; rw [mo_cast, g2_cast] at a2
  rw [mox_cast, g1_cast] at b1; rw [mox_cast, g2_cast] at b2
  rw [moy_cast, g1_cast] at c1; rw [moy_cast, g2_cast] at c2
  refine ⟨by exact_mod_cast hx, by exact_mod_cast hy, ?_, ?_, ?_, ?_⟩
  · rw [f1, ← a1]; rw [f1] at e1; exact_mod_cast e1
  · rw [f2, ← a2]; rw [f2] at e2; exact_mod_cast e2
  · rw [tr, j11, j22, ← b1, ← c2]; rw [tr, j11, j22] at ht; exact_mod_cast ht
  · rw [de, j11, j12, j21, j22, ← b1, ← b2, ← c1, ← c2]; rw [de, j11, j12, j21, j22] at hd; exact_mod_cast hd

theorem Wit.sound (rx : List Rx) (w : Wit) (h : w.ok rx = true) : BistableEq' rx := by
  obtain ⟨hk, h1, h2, h3, hne, hr, he, s, s'⟩ := of_decide_eq_true h
  refine ⟨fun e => (kOf rx w.k e : ℝ), w.u1, w.u2, w.d, w.x, w.y, w.X, w.Y, _, fun e he => by exact_mod_cast hk e he,
    by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, fun h => hne ?_, hr, ?_, s.cast, s'.cast⟩
  · exact_mod_cast (Prod.mk.inj h).1
  · intro h0
    apply he
    have : ((ed w.x w.y w.X w.Y (rx.getD w.r ((0, 0), (0, 0))) : ℚ) : ℝ) = 0 := by
      rw [← h0]; simp [ed, mo, g1, g2]
    exact_mod_cast this

end Bistab
