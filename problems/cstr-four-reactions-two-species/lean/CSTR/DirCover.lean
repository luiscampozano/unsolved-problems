import CSTR.DirTables

/-!
# Every set of directed reactions without an atom lies in one of the 36 maximal sets

The `2 ^ 26` sets are not enumerated.  `cov X` starts from an allowed set `X` (a mask).  If `X` lies in a maximal set it
stops; otherwise it takes an atom inside `X` and branches: a set without that atom misses at least one of its reactions.
-/

namespace CSTR.Coverage

/-- The branching check.  `n` bounds the depth. -/
def cov : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, X => max36.any (fun M => Nat.beq (Nat.land X M) X) ||
      match atoms32.find? (fun a => Nat.beq (Nat.land a.1 X) a.1) with
      | none => false
      | some a => a.2.all fun i => cov n (Nat.xor X (Nat.pow 2 i))

lemma cov_sound (S : ℕ → Prop) : ∀ n X, cov n X = true → (∀ i, S i → X.testBit i = true) →
    (∃ M ∈ max36, ∀ i, S i → M.testBit i = true) ∨ ∃ a ∈ atoms32, ∀ i ∈ a.2, S i
  | 0, _, h, _ => by simp [cov] at h
  | n + 1, X, h, hS => by
    rw [cov, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨M, hM, h1⟩ := List.any_eq_true.1 h
      have h2 : X &&& M = X := Nat.eq_of_beq_eq_true h1
      refine Or.inl ⟨M, hM, fun i hi => ?_⟩
      have h3 := hS i hi
      rw [← h2, Nat.testBit_and, Bool.and_eq_true] at h3
      exact h3.2
    · split at h
      · simp at h
      · rename_i a ha
        by_cases hall : ∀ i ∈ a.2, S i
        · exact Or.inr ⟨a, List.mem_of_find?_eq_some ha, hall⟩
        · push Not at hall
          obtain ⟨i, hi, hn⟩ := hall
          refine cov_sound S n _ (List.all_eq_true.1 h i hi) fun j hj => ?_
          have hij : i ≠ j := fun h => hn (h ▸ hj)
          show (X ^^^ 2 ^ i).testBit j = true
          rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne hij, hS j hj]; rfl

theorem cov_all : cov 27 (2 ^ 26 - 1) = true := by decide +kernel

end CSTR.Coverage
