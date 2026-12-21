import CSTR.Coverage
import CSTR.W13_1

/-!
# Two species, 13 reversible reactions: the list of witnesses is complete

`all13_j` collects the witness theorems of `W13_j`; `reps13` says that no network is missing.
-/

namespace CSTR.Coverage

def l13_1 : List ℕ := [8191]

theorem all13_1 : ∀ s ∈ l13_1, NondegMultistationary 2 (netOf s) := by
  unfold l13_1
  simp only [List.forall_mem_cons]
  exact ⟨W13_1.net_13_0, fun _ h => absurd h List.not_mem_nil⟩

theorem reps13 : reps 13 = l13_1 := by
  decide +kernel

theorem ms13 : ∀ s ∈ reps 13, NondegMultistationary 2 (netOf s) := by
  rw [reps13]
  intro s h
  exact all13_1 s h

/-- 1 networks up to exchanging `A` and `B`. -/
theorem count13 : (reps 13).length = 1 := by rw [reps13]; decide +kernel

/-- There are 1 networks on exactly two species with 13 reversible reactions. -/
theorem total13 : (nets 13).length = 1 := by decide +kernel

end CSTR.Coverage
