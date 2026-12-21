import CSTR.Size2
import CSTR.Size3
import CSTR.Size4
import CSTR.Size5
import CSTR.Size6
import CSTR.Size7
import CSTR.Size8
import CSTR.Size9
import CSTR.Size10
import CSTR.Size11
import CSTR.Size12
import CSTR.Size13

/-!
# Every reversible network on two species that contains a minimal one is multistationary
-/

namespace CSTR.Coverage

theorem rep_mem : ∀ s < 8192, hasMin s = true → 2 ≤ size s ∧ size s ≤ 13 ∧ rep s ∈ reps (size s) := by
  have h : ∀ a < 128, ∀ b < 64, let s := 64 * a + b; hasMin s = true → 2 ≤ size s ∧ size s ≤ 13 ∧
      rep s < 8192 ∧ size (rep s) = size s ∧ hasMin (rep s) = true ∧ rep (rep s) = rep s := by decide +kernel
  intro s hs hm
  have e : 64 * (s / 64) + s % 64 = s := Nat.div_add_mod s 64
  have := h (s / 64) (by omega) (s % 64) (by omega)
  simp only [e] at this
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := this hm
  refine ⟨h1, h2, ?_⟩
  simp [reps, List.mem_filter, h3, h4, h5, h6]

/-- **F1.** Every one of the 8192 sets of reversible reactions that contains one of the 13 minimal networks is, up to
exchanging `A` and `B`, nondegenerately multistationary. -/
theorem multistationary_of_hasMin (s : ℕ) (hs : s < 8192) (hm : hasMin s = true) :
    NondegMultistationary 2 (netOf (rep s)) := by
  obtain ⟨h1, h2, h3⟩ := rep_mem s hs hm
  generalize size s = r at h1 h2 h3
  have : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ms2 _ h3
  · exact ms3 _ h3
  · exact ms4 _ h3
  · exact ms5 _ h3
  · exact ms6 _ h3
  · exact ms7 _ h3
  · exact ms8 _ h3
  · exact ms9 _ h3
  · exact ms10 _ h3
  · exact ms11 _ h3
  · exact ms12 _ h3
  · exact ms13 _ h3

end CSTR.Coverage
