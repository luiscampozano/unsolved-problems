import CSTR3.Img
import CSTR3.OrData

/-!
# Search for atoms inside atoms (used by `Min.lean`)

`orP` is a binary tree over the atoms (node `i` has children `2 i`, `2 i + 1`; the leaf of atom `q` is `2048 + q`); each
node holds the union of its leaves.  It is only a way to search fast for the atoms that contain a given image.
-/

namespace CSTR3

/-- `getM`, written with the operations that the kernel computes fastest. -/
def gm (A i : ℕ) : ℕ := Nat.land (Nat.shiftRight A (Nat.mul 84 i)) 19342813113834066795298815
lemma gm_eq (A i : ℕ) : gm A i = getM A i := by
  have h : full = 19342813113834066795298815 := by norm_num [full]
  unfold getM; rw [h]; rfl

/-- Unions are correct. -/
def orChk (i : ℕ) : Bool :=
  fM (gm orP (2 * i) ||| gm orP (2 * i + 1)) fun x => Nat.beq (x &&& gm orP i) x

theorem or_ok : allR orChk 11 0 = true := by decide +kernel
theorem leaf_ok : ∀ q < nAtoms, gm orP (2048 + q) = gm atomsP q := by decide +kernel

/-- Below node `i`, at depth `d`, only leaf `c` contains `y`, and it is equal to `y`. -/
def srch (c y : ℕ) : ℕ → ℕ → Bool
  | 0, i => fM (gm orP i) fun o => Bool.rec true (Bool.rec false (Nat.beq c i) (Nat.beq o y)) (Nat.beq (Nat.land o y) y)
  | d + 1, i => fM (gm orP i) fun o =>
      Bool.rec true (Bool.rec false (srch c y d (Nat.add (Nat.mul 2 i) 1)) (srch c y d (Nat.mul 2 i))) (Nat.beq (Nat.land o y) y)

/-- Image `a` is contained in no atom, except perhaps being equal to its own. -/
def minChk (a : ℕ) : Bool :=
  !Nat.blt a nImgs || fM (gm imgP a) fun y => srch (2048 + a / 6) y 11 1

theorem min_ok0 : allR minChk 11 0 = true := by decide +kernel
theorem min_ok1 : allR minChk 11 2048 = true := by decide +kernel
theorem min_ok2 : allR minChk 11 4096 = true := by decide +kernel
theorem min_ok3 : allR minChk 11 6144 = true := by decide +kernel

end CSTR3
