import Bistab.Tables

/-!
# Every set of reactions contains a minimal network or lies in a maximal set

The `2 ^ 26` sets are not enumerated.  A tree asks, one reaction at a time, whether it is present.  `X` is the mask of the
reactions not yet excluded and `R` the mask of those known to be present.  A leaf names a minimal network inside `R` or a
maximal set that contains `X`.
-/

namespace Bistab

/-- A leaf `m b j`: minimal network `j` (exchanged if `b`).  A leaf `x b j`: maximal set `j`.  `s i no yes`: reaction `i`. -/
inductive Tr
  | m (b : Bool) (j : ℕ)
  | x (b : Bool) (j : ℕ)
  | s (i : ℕ) (no yes : Tr)

def mm (b : Bool) : List ℕ := bif b then mm2 else mm1
def xm (b : Bool) : List ℕ := bif b then xm2 else xm1

def Tr.ok : Tr → ℕ → ℕ → Bool
  | .m b j, _, R => Nat.blt j 162 && Nat.beq (Nat.land ((mm b).getD j 0) R) ((mm b).getD j 0)
  | .x b j, X, _ => Nat.blt j 33 && Nat.beq (Nat.land X ((xm b).getD j 0)) X
  | .s i no yes, X, R => Nat.blt i 26 && no.ok (Nat.land X (Nat.xor 67108863 (Nat.pow 2 i))) R && yes.ok X (Nat.lor R (Nat.pow 2 i))

lemma land_bit {a b : ℕ} (h : Nat.land a b = a) {i : ℕ} (hi : a.testBit i = true) : b.testBit i = true := by
  have h' : a &&& b = a := h
  rw [← h', Nat.testBit_and, Bool.and_eq_true] at hi
  exact hi.2

theorem Tr.sound (S : ℕ → Prop) (hS : ∀ i, S i → i < 26) : ∀ (t : Tr) (X R : ℕ), t.ok X R = true →
    (∀ i, S i → X.testBit i = true) → (∀ i, R.testBit i = true → S i) →
    (∃ b, ∃ j < 162, ∀ i, ((mm b).getD j 0).testBit i = true → S i) ∨
      ∃ b, ∃ j < 33, ∀ i, S i → ((xm b).getD j 0).testBit i = true
  | .m b j, X, R, h, _, hR => by
    rw [Tr.ok, Bool.and_eq_true] at h
    exact Or.inl ⟨b, j, by simpa using h.1, fun i hi => hR i (land_bit (Nat.eq_of_beq_eq_true h.2) hi)⟩
  | .x b j, X, R, h, hX, _ => by
    rw [Tr.ok, Bool.and_eq_true] at h
    exact Or.inr ⟨b, j, by simpa using h.1, fun i hi => land_bit (Nat.eq_of_beq_eq_true h.2) (hX i hi)⟩
  | .s i no yes, X, R, h, hX, hR => by
    rw [Tr.ok, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨hi, h1⟩, h2⟩ := h
    by_cases hs : S i
    · refine Tr.sound S hS yes _ _ h2 hX fun j hj => ?_
      have hj : (R ||| 2 ^ i).testBit j = true := hj
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hj
      rcases hj with hj | hj
      · exact hR j hj
      · have : i = j := by simpa using hj
        exact this ▸ hs
    · refine Tr.sound S hS no _ _ h1 (fun j hj => ?_) hR
      have hij : i ≠ j := fun h => hs (h ▸ hj)
      show (X &&& (67108863 ^^^ 2 ^ i)).testBit j = true
      have h26 : (67108863 : ℕ).testBit j = true := by
        have : ∀ j < 26, (67108863 : ℕ).testBit j = true := by decide +kernel
        exact this j (hS j hj)
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_of_ne hij, hX j hj, h26]; rfl

end Bistab
