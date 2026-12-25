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

/-- Image `a` contains the permuted reaction of every reaction of its atom. -/
def imgChk (a : ℕ) : Bool :=
  !Nat.blt a nImgs || (Nat.blt (a / 6) nAtoms && fN (getM atomsP (a / 6)) fun x => fN (getM imgP a) fun y =>
    (List.range 84).all fun r => !x.testBit r || y.testBit (nthD (pTab.getD (a % 6) []) r))

theorem img_ok : allR imgChk 13 0 = true := by decide +kernel

theorem pTab_ok : ∀ s < 6, ∀ r < 84, rxi (nthD (pTab.getD s []) r) = pmr (perms.getD s 1) (rxi r) := by decide +kernel

end CSTR3
