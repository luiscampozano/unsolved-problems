import CSTR3.Cert
import CSTR3.AtomData

/-! # The table of images of the atoms under the permutations of the species -/

namespace CSTR3

/-- `∀ x ∈ [b, b + 2^d), f x`, by halves. -/
def allR (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, b => f b
  | d + 1, b => allR f d b && allR f d (b + 2 ^ d)

lemma allR_spec (f : ℕ → Bool) : ∀ d b, allR f d b = true → ∀ x, b ≤ x → x < b + 2 ^ d → f x = true := by
  intro d
  induction d with
  | zero => intro b h x h1 h2; rw [show x = b by simp at h2; omega]; exact h
  | succ d ih =>
    intro b h x h1 h2
    simp only [allR, Bool.and_eq_true] at h
    rw [pow_succ] at h2
    rcases lt_or_ge x (b + 2 ^ d) with h3 | h3
    · exact ih b h.1 x h1 h3
    · exact ih _ h.2 x h3 (by omega)

/-- Like `fN`, with `Nat.succ` (faster in the kernel). -/
def fM {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n
lemma fM_eq {α : Type} (n : ℕ) (k : ℕ → α) : fM n k = k n := by cases n <;> rfl

/-- Bit `i` of `x` is bit `l i` of `y`, for every position `i` of the list `l`. -/
def permChk (y : ℕ) (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun p _ ih x =>
    Bool.rec false (fM (Nat.div x 2) ih) (Nat.beq (Nat.mod x 2) (Nat.mod (Nat.shiftRight y p) 2))) l

lemma rec_and {b t : Bool} (h : (Bool.rec false t b : Bool) = true) : b = true ∧ t = true := by
  cases b
  · exact absurd h Bool.false_ne_true
  · exact ⟨rfl, h⟩

lemma permChk_spec (y : ℕ) : ∀ (l : List ℕ) (x : ℕ), permChk y l x = true → ∀ i < l.length, x.testBit i = y.testBit (nthD l i) := by
  intro l
  induction l with
  | nil => intro x _ i hi; simp at hi
  | cons p l ih =>
    intro x h i hi
    have h := rec_and h
    rcases i with _ | i
    · have h1 : x % 2 = (y >>> p) % 2 := Nat.eq_of_beq_eq_true h.1
      rw [Nat.shiftRight_eq_div_pow] at h1
      simp only [nthD, Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one, h1]
    · rw [Nat.testBit_succ]
      have h2 := h.2
      rw [fM_eq] at h2
      exact ih (x / 2) h2 i (by simpa using hi)

theorem pTab_len : ∀ s < 6, (pTab.getD s []).length = 84 := by decide +kernel

/-- Image `a` is exactly its atom, permuted. -/
def imgChk (a : ℕ) : Bool :=
  !Nat.blt a nImgs || (Nat.blt (a / 6) nAtoms && fM (getM atomsP (a / 6)) fun x => fM (getM imgP a) fun y =>
    permChk y (pTab.getD (a % 6) []) x)

theorem img_ok : allR imgChk 13 0 = true := by decide +kernel

theorem pTab_ok : ∀ s < 6, ∀ r < 84, rxi (nthD (pTab.getD s []) r) = pmr (perms.getD s 1) (rxi r) := by decide +kernel

end CSTR3
