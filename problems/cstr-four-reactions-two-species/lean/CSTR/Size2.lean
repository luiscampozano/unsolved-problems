import CSTR.Coverage
import CSTR.W2_1

/-!
# Two species, 2 reversible reactions: the list of witnesses is complete

`all2_j` collects the witness theorems of `W2_j`; `reps2` says that no network is missing.
-/

namespace CSTR.Coverage

def l2_1 : List ℕ := [10, 72, 80, 144, 192, 528, 576, 2064, 2112]

theorem all2_1 : ∀ s ∈ l2_1, NondegMultistationary 2 (netOf s) := by
  unfold l2_1
  simp only [List.forall_mem_cons]
  exact ⟨W2_1.net_2_12, W2_1.net_2_23, W2_1.net_2_30, W2_1.net_2_33, W2_1.net_2_37, W2_1.net_2_34, W2_1.net_2_38, W2_1.net_2_35, W2_1.net_2_39, fun _ h => absurd h List.not_mem_nil⟩

theorem reps2 : reps 2 = l2_1 := by
  decide +kernel

theorem ms2 : ∀ s ∈ reps 2, NondegMultistationary 2 (netOf s) := by
  rw [reps2]
  intro s h
  exact all2_1 s h

/-- 9 networks up to exchanging `A` and `B`. -/
theorem count2 : (reps 2).length = 9 := by rw [reps2]; decide +kernel

/-- There are 42 networks on exactly two species with 2 reversible reactions. -/
theorem total2 : (nets 2).length = 42 := by decide +kernel

end CSTR.Coverage
