import CSTR.Nondeg

/-!
# Multistationary networks: two species, 13 reversible reactions

Each theorem gives explicit positive rate constants and two different positive steady states,
both nondegenerate, checked by the Lean kernel (scripts/f1_lean.py, catalog/f1_witnesses.json).
-/

namespace CSTR.W13_1

/-- Network 13.0: 0 ⇄ 2A ; 0 ⇄ A + B ; 0 ⇄ 2B ; A ⇄ 2A ; A ⇄ A + B ; A ⇄ B ; A ⇄ 2B ; 2A ⇄ A + B ; 2A ⇄ B ; 2A ⇄ 2B ; A + B ⇄ B ; A + B ⇄ 2B ; B ⇄ 2B. -/
theorem net_13_0 : NondegMultistationary 2 [([0, 0], [2, 0]), ([2, 0], [0, 0]), ([0, 0], [1, 1]), ([1, 1], [0, 0]), ([0, 0], [0, 2]), ([0, 2], [0, 0]), ([1, 0], [2, 0]), ([2, 0], [1, 0]), ([1, 0], [1, 1]), ([1, 1], [1, 0]), ([1, 0], [0, 1]), ([0, 1], [1, 0]), ([1, 0], [0, 2]), ([0, 2], [1, 0]), ([2, 0], [1, 1]), ([1, 1], [2, 0]), ([2, 0], [0, 1]), ([0, 1], [2, 0]), ([2, 0], [0, 2]), ([0, 2], [2, 0]), ([1, 1], [0, 1]), ([0, 1], [1, 1]), ([1, 1], [0, 2]), ([0, 2], [1, 1]), ([0, 1], [0, 2]), ([0, 2], [0, 1])] :=
  ⟨[(13/18 : ℚ), (19/18 : ℚ), (179/177 : ℚ), (33751/177 : ℚ), (1 : ℚ), (1 : ℚ), (10000 : ℚ), (5742 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (10000 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (313 : ℚ), (1 : ℚ), (9680 : ℚ), (1 : ℚ)], [(1 : ℚ), (1 : ℚ)], [(1 : ℚ), (1 : ℚ)],
   [(2 : ℚ), (1/3 : ℚ)], [(5/2 : ℚ), (5/4 : ℚ)], by decide +kernel⟩

end CSTR.W13_1
