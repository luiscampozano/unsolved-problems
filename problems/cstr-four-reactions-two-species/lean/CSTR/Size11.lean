import CSTR.Coverage
import CSTR.W11_1

/-!
# Two species, 11 reversible reactions: the list of witnesses is complete

`all11_j` collects the witness theorems of `W11_j`; `reps11` says that no network is missing.
-/

namespace CSTR.Coverage

def l11_1 : List ℕ := [2047, 3071, 3583, 3839, 3967, 4031, 4063, 4079, 4087, 4091, 4093, 5119, 5631, 5887, 6015, 6111, 6139, 6141, 6655, 6911, 7039, 7103, 7135, 7151, 7163, 7165, 7423, 7647, 7675, 7677, 7807, 7871, 7903, 7931, 7933, 8059, 8123, 8155, 8157, 8171, 8179, 8185, 8186]

theorem all11_1 : ∀ s ∈ l11_1, NondegMultistationary 2 (netOf s) := by
  unfold l11_1
  simp only [List.forall_mem_cons]
  exact ⟨W11_1.net_11_2, W11_1.net_11_8, W11_1.net_11_3, W11_1.net_11_12, W11_1.net_11_4, W11_1.net_11_14, W11_1.net_11_22, W11_1.net_11_17, W11_1.net_11_19, W11_1.net_11_28, W11_1.net_11_37, W11_1.net_11_5, W11_1.net_11_0, W11_1.net_11_9, W11_1.net_11_1, W11_1.net_11_20, W11_1.net_11_25, W11_1.net_11_35, W11_1.net_11_6, W11_1.net_11_13, W11_1.net_11_7, W11_1.net_11_15, W11_1.net_11_23, W11_1.net_11_18, W11_1.net_11_29, W11_1.net_11_38, W11_1.net_11_10, W11_1.net_11_21, W11_1.net_11_26, W11_1.net_11_36, W11_1.net_11_11, W11_1.net_11_16, W11_1.net_11_24, W11_1.net_11_30, W11_1.net_11_39, W11_1.net_11_27, W11_1.net_11_31, W11_1.net_11_34, W11_1.net_11_40, W11_1.net_11_32, W11_1.net_11_33, W11_1.net_11_41, W11_1.net_11_42, fun _ h => absurd h List.not_mem_nil⟩

theorem reps11 : reps 11 = l11_1 := by
  decide +kernel

theorem ms11 : ∀ s ∈ reps 11, NondegMultistationary 2 (netOf s) := by
  rw [reps11]
  intro s h
  exact all11_1 s h

/-- 43 networks up to exchanging `A` and `B`. -/
theorem count11 : (reps 11).length = 43 := by rw [reps11]; decide +kernel

/-- There are 43 networks on exactly two species with 11 reversible reactions. -/
theorem total11 : (nets 11).length = 43 := by decide +kernel

end CSTR.Coverage
