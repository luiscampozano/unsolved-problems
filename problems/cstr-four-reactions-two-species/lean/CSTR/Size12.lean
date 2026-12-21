import CSTR.Coverage
import CSTR.W12_1

/-!
# Two species, 12 reversible reactions: the list of witnesses is complete

`all12_j` collects the witness theorems of `W12_j`; `reps12` says that no network is missing.
-/

namespace CSTR.Coverage

def l12_1 : List ℕ := [4095, 6143, 7167, 7679, 7935, 8159, 8187, 8189]

theorem all12_1 : ∀ s ∈ l12_1, NondegMultistationary 2 (netOf s) := by
  unfold l12_1
  simp only [List.forall_mem_cons]
  exact ⟨W12_1.net_12_2, W12_1.net_12_0, W12_1.net_12_3, W12_1.net_12_1, W12_1.net_12_4, W12_1.net_12_5, W12_1.net_12_6, W12_1.net_12_7, fun _ h => absurd h List.not_mem_nil⟩

theorem reps12 : reps 12 = l12_1 := by
  decide +kernel

theorem ms12 : ∀ s ∈ reps 12, NondegMultistationary 2 (netOf s) := by
  rw [reps12]
  intro s h
  exact all12_1 s h

/-- 8 networks up to exchanging `A` and `B`. -/
theorem count12 : (reps 12).length = 8 := by rw [reps12]; decide +kernel

/-- There are 8 networks on exactly two species with 12 reversible reactions. -/
theorem total12 : (nets 12).length = 8 := by decide +kernel

end CSTR.Coverage
