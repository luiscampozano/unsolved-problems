import CSTR3.Cov3
import CSTR3.Tab3

/-!
# Minimal bistable networks with four reactions: the checker

A witness (`W3`) proves that a network is bistable.  If it has four reactions and contains no permuted copy of a network of `min2` or `min3`, then by
`bistable_three_iff` no smaller part of it is bistable, so it is minimal (`FourMin.lean`).  The files `F4_*` check a list of networks.
This gives networks that ARE minimal; that there are no others is computed, not proved here.
-/

set_option maxRecDepth 1000000

namespace CSTR3

open KB Finset

/-- The masks of all the permuted copies of the networks of `min2` and `min3`. -/
def bad23 : List ℕ := (min2 ++ (min3a ++ min3b)).flatMap fun L => (List.range 6).map fun t => netM (imL t L)

/-- Four different reactions, no copy of a smaller bistable network, and the smallest mask among its permutations. -/
def chk4 (bad : List ℕ) (L : List ℕ) : Bool :=
  Nat.beq L.length 4 && decide L.Nodup && ltL L && (bad.all fun b => !(Nat.beq (Nat.land b (netM L)) b)) &&
    (List.range 6).all fun t => Nat.ble (netM L) (netM (imL t L))

lemma netM_sub {A L : List ℕ} (ha : ∀ i ∈ A, i < 84) (hl : ∀ i ∈ L, i < 84) (h : netL A ⊆ netL L) : Nat.land (netM A) (netM L) = netM A := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  show (netM A &&& netM L).testBit i = _
  rw [Nat.testBit_and]
  cases e : (netM A).testBit i with
  | false => rfl
  | true =>
    have hi := (netM_bit _ _).1 e
    obtain ⟨j, hj, e'⟩ := mem_netL.1 (h (mem_netL.2 ⟨i, hi, rfl⟩))
    rw [rxi_inj (hl j hj) (ha i hi) e'] at hj
    rw [(netM_bit _ _).2 hj]; rfl

/-- Strictly increasing list with all its members in `(a, hi]`. -/
def inc (hi : ℕ) : List ℕ → ℕ → Bool
  | [], a => Nat.ble a hi
  | b :: l, a => Nat.blt a b && inc hi l b

lemma inc_le {hi : ℕ} : ∀ {l : List ℕ} {a b : ℕ}, a ≤ b → inc hi l b = true → inc hi l a = true
  | [], _, _, h, e => Nat.ble_eq_true_of_le (h.trans (Nat.le_of_ble_eq_true e))
  | c :: l, _, _, h, e => by
    simp only [inc, Bool.and_eq_true, Nat.blt_eq] at e ⊢; exact ⟨h.trans_lt e.1, e.2⟩
lemma inc_append {m hi : ℕ} : ∀ {l l' : List ℕ} {a : ℕ}, inc m l a = true → inc hi l' m = true → inc hi (l ++ l') a = true
  | [], _, _, h, h' => inc_le (Nat.le_of_ble_eq_true h) h'
  | b :: l, _, _, h, h' => by
    simp only [inc, List.cons_append, Bool.and_eq_true] at h ⊢; exact ⟨h.1, inc_append h.2 h'⟩
lemma inc_lt {hi : ℕ} : ∀ {l : List ℕ} {a : ℕ}, inc hi l a = true → ∀ b ∈ l, a < b
  | [], _, _, _, hb => absurd hb (by simp)
  | c :: l, _, h, b, hb => by
    simp only [inc, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h.1
    · exact h.1.trans (inc_lt h.2 b hb)
lemma inc_nodup {hi : ℕ} : ∀ {l : List ℕ} {a : ℕ}, inc hi l a = true → l.Nodup
  | [], _, _ => List.nodup_nil
  | c :: l, _, h => by
    simp only [inc, Bool.and_eq_true] at h
    exact List.nodup_cons.2 ⟨fun hc => lt_irrefl _ (inc_lt h.2 c hc), inc_nodup h.2⟩

/-- What each file of witnesses proves about its list. -/
def Good4 (bad : List ℕ) (ws : List W3) : Prop := (∀ w ∈ ws, w.OK) ∧ ∀ w ∈ ws, chk4 bad (w.L.map Prod.fst) = true
lemma good4_nil {bad : List ℕ} : Good4 bad [] := ⟨by simp, by simp⟩
lemma Good4.append {bad : List ℕ} {a b : List W3} (h : Good4 bad a) (h' : Good4 bad b) : Good4 bad (a ++ b) :=
  ⟨fun w hw => (List.mem_append.1 hw).elim (h.1 w) (h'.1 w), fun w hw => (List.mem_append.1 hw).elim (h.2 w) (h'.2 w)⟩
lemma good4_mk {bad : List ℕ} {ws : List W3} (h : ∀ w ∈ ws, w.OK) (h' : (ws.all fun w => chk4 bad (w.L.map Prod.fst)) = true) : Good4 bad ws :=
  ⟨h, List.all_eq_true.1 h'⟩
def masks (ws : List W3) : List ℕ := ws.map fun w => netM (w.L.map Prod.fst)
lemma masks_append (a b : List W3) : masks (a ++ b) = masks a ++ masks b := List.map_append

end CSTR3
