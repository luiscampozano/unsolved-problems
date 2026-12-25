import CSTR3.Table

/-!
# Covering all networks without an atom

Networks are read as sets of numbers `< 84`.  `X` (known to be present) and `B` (known to be absent) are bit masks.  The
tree is a stream of 24-bit instructions, read by `run`:
* `0, j`: every reaction outside `S_j` is absent, so the network is contained in `S_j`;
* `1, a, r`: the atom number `a` is contained in `X ∪ {r}`, so `r` is absent;
* `2, r`: two cases, `r` present and `r` absent.
-/

namespace CSTR3

abbrev full : ℕ := 2 ^ 84 - 1

/-- Mask number `i` of a packed list of 84-bit masks. -/
def getM (A i : ℕ) : ℕ := A >>> (84 * i) &&& full

def nthD : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => nthD l i

/-- Runs the stream; returns the unread part, or `none` if a check fails. -/
def run (A cnt : ℕ) (Ss : List ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _ => none
  | f + 1, c, X, B =>
    match c % 4 with
    | 0 => if Nat.beq ((nthD Ss (c / 4 % 512) ||| B) &&& full) full && Nat.blt (c / 4 % 512) Ss.length then some (c >>> 24) else none
    | 1 =>
      let a := c / 2048 % 8192
      let r := c / 4 % 512
      if Nat.blt a cnt && Nat.beq (getM A a &&& (X ||| 2 ^ r)) (getM A a) then run A cnt Ss f (c >>> 24) X (B ||| 2 ^ r) else none
    | _ =>
      let r := c / 4 % 512
      if Nat.blt r 84 then
        match run A cnt Ss f (c >>> 24) (X ||| 2 ^ r) B with
        | none => none
        | some c' => run A cnt Ss f c' X (B ||| 2 ^ r)
      else none

lemma testBit_or_pow (X r i : ℕ) : (X ||| 2 ^ r).testBit i = true ↔ X.testBit i = true ∨ i = r := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm (a := r)]

lemma nthD_mem : ∀ (l : List ℕ) (i : ℕ), i < l.length → nthD l i ∈ l
  | [], i, h => absurd h (by simp)
  | a :: l, 0, _ => by simp [nthD]
  | a :: l, i + 1, h => by
    simp only [nthD, List.mem_cons]; exact Or.inr (nthD_mem l i (by simpa using h))

theorem run_sound {A cnt : ℕ} {Ss : List ℕ} {P : ℕ → Prop}
    (hA : ∀ a < cnt, ¬ ∀ i, (getM A a).testBit i = true → P i) :
    ∀ (f c X B : ℕ), (∀ i, X.testBit i = true → P i) → (∀ i, B.testBit i = true → ¬ P i) →
      run A cnt Ss f c X B ≠ none → ∃ s ∈ Ss, ∀ i < 84, P i → s.testBit i = true := by
  intro f
  induction f with
  | zero => intro c X B _ _ h; exact absurd rfl h
  | succ f ih =>
    intro c X B hX hB h
    unfold run at h
    split at h
    · split at h
      · rename_i hc
        rw [Bool.and_eq_true] at hc
        have h1 := Nat.eq_of_beq_eq_true hc.1
        have h2 : c / 4 % 512 < Ss.length := by simpa [Nat.blt_eq] using hc.2
        refine ⟨_, nthD_mem _ _ h2, fun i hi hPi => ?_⟩
        have h3 := congrArg (fun x => Nat.testBit x i) h1
        have hf : full.testBit i = true := by rw [Nat.testBit_two_pow_sub_one]; simpa using hi
        simp only [Nat.testBit_and, Nat.testBit_or, hf, Bool.and_true, Bool.or_eq_true] at h3
        exact h3.resolve_right fun hb => hB i hb hPi
      · exact absurd rfl h
    · simp only at h
      split at h
      · rename_i hc
        rw [Bool.and_eq_true] at hc
        have h1 := Nat.eq_of_beq_eq_true hc.2
        have h2 : c / 2048 % 8192 < cnt := by simpa [Nat.blt_eq] using hc.1
        refine ih _ X _ hX (fun i hi hPi => ?_) h
        rcases (testBit_or_pow _ _ _).1 hi with hi | rfl
        · exact hB i hi hPi
        · refine hA _ h2 fun j hj => ?_
          have h3 := congrArg (fun x => Nat.testBit x j) h1
          simp only [Nat.testBit_and, hj, Bool.true_and] at h3
          rcases (testBit_or_pow _ _ _).1 h3 with h4 | rfl
          · exact hX j h4
          · exact hPi
      · exact absurd rfl h
    · simp only at h
      split at h
      · by_cases hr : P (c / 4 % 512)
        · refine ih (c >>> 24) (X ||| 2 ^ (c / 4 % 512)) B (fun i hi => ?_) hB ?_
          · rcases (testBit_or_pow _ _ _).1 hi with hi | rfl
            · exact hX i hi
            · exact hr
          · intro h0; rw [h0] at h; exact h rfl
        · split at h
          · exact absurd rfl h
          · refine ih _ X _ hX (fun i hi => ?_) h
            rcases (testBit_or_pow _ _ _).1 hi with hi | rfl
            · exact hB i hi
            · exact hr
      · exact absurd rfl h

end CSTR3
