import CSTR.Nondeg

/-!
# The 16 atoms on two species (directed reactions) are multistationary

Each theorem gives explicit positive rate constants and two different positive steady states,
both nondegenerate, checked by the Lean kernel (scripts/f1_lean.py, catalog/f1_witnesses.json).
-/

namespace CSTR.AtomsDir

/-- Atom 0: A + B → 0 ; A → 2A. -/
theorem atom_0 : NondegMultistationary 2 [([1, 1], [0, 0]), ([1, 0], [2, 0])] :=
  ⟨[(1875 : ℚ), (3126 : ℚ)], [(1250 : ℚ), (10000 : ℚ)], [(1 : ℚ), (2500 : ℚ)],
   [(2/3 : ℚ), (8/3 : ℚ)], [(4/5 : ℚ), (5/2 : ℚ)], by decide +kernel⟩

/-- Atom 1: A → 2B ; 2B → 2A. -/
theorem atom_1 : NondegMultistationary 2 [([1, 0], [0, 2]), ([0, 2], [2, 0])] :=
  ⟨[(331/27 : ℚ), (861/836 : ℚ)], [(37310/5643 : ℚ), (4490/5643 : ℚ)], [(9 : ℚ), (4 : ℚ)],
   [(1 : ℚ), (8/3 : ℚ)], [(10 : ℚ), (10 : ℚ)], by decide +kernel⟩

/-- Atom 2: A → 2B ; 2B → A + B. -/
theorem atom_2 : NondegMultistationary 2 [([1, 0], [0, 2]), ([0, 2], [1, 1])] :=
  ⟨[(2529/64 : ℚ), (31116/3995 : ℚ)], [(3103821/255680 : ℚ), (127987/127840 : ℚ)], [(1 : ℚ), (29 : ℚ)],
   [(3/5 : ℚ), (5/4 : ℚ)], [(5/3 : ℚ), (8/3 : ℚ)], by decide +kernel⟩

/-- Atom 3: A → 2B ; A + B → 2A. -/
theorem atom_3 : NondegMultistationary 2 [([1, 0], [0, 2]), ([1, 1], [2, 0])] :=
  ⟨[(29/7 : ℚ), (10/3 : ℚ)], [(20/21 : ℚ), (16/21 : ℚ)], [(3 : ℚ), (2 : ℚ)],
   [(1/4 : ℚ), (1 : ℚ)], [(2 : ℚ), (2 : ℚ)], by decide +kernel⟩

/-- Atom 4: A → A + B ; 2B → 2A. -/
theorem atom_4 : NondegMultistationary 2 [([1, 0], [1, 1]), ([0, 2], [2, 0])] :=
  ⟨[(618/11 : ℚ), (33/32 : ℚ)], [(87/16 : ℚ), (147/176 : ℚ)], [(6 : ℚ), (69 : ℚ)],
   [(4 : ℚ), (3 : ℚ)], [(5/4 : ℚ), (1 : ℚ)], by decide +kernel⟩

/-- Atom 5: A → A + B ; 2B → A. -/
theorem atom_5 : NondegMultistationary 2 [([1, 0], [1, 1]), ([0, 2], [1, 0])] :=
  ⟨[(17 : ℚ), (3/2 : ℚ)], [(1 : ℚ), (1 : ℚ)], [(7 : ℚ), (3 : ℚ)],
   [(1 : ℚ), (2 : ℚ)], [(5/3 : ℚ), (8/3 : ℚ)], by decide +kernel⟩

/-- Atom 6: A → A + B ; 2B → A + B. -/
theorem atom_6 : NondegMultistationary 2 [([1, 0], [1, 1]), ([0, 2], [1, 1])] :=
  ⟨[(22/5 : ℚ), (15/2 : ℚ)], [(9/8 : ℚ), (39/40 : ℚ)], [(3 : ℚ), (7 : ℚ)],
   [(1 : ℚ), (1/2 : ℚ)], [(6 : ℚ), (3/2 : ℚ)], by decide +kernel⟩

/-- Atom 7: A → A + B ; A + B → 2A. -/
theorem atom_7 : NondegMultistationary 2 [([1, 0], [1, 1]), ([1, 1], [2, 0])] :=
  ⟨[(113/3 : ℚ), (33/32 : ℚ)], [(11/8 : ℚ), (31/24 : ℚ)], [(11 : ℚ), (2 : ℚ)],
   [(1/5 : ℚ), (4 : ℚ)], [(1/2 : ℚ), (8 : ℚ)], by decide +kernel⟩

/-- Atom 8: A → 2A ; A + B → 2A ; A + B → B. -/
theorem atom_8 : NondegMultistationary 2 [([1, 0], [2, 0]), ([1, 1], [2, 0]), ([1, 1], [0, 1])] :=
  ⟨[(19/12 : ℚ), (60/7 : ℚ), (437/42 : ℚ)], [(1 : ℚ), (55/7 : ℚ)], [(1 : ℚ), (1 : ℚ)],
   [(4/5 : ℚ), (1 : ℚ)], [(1/4 : ℚ), (5/2 : ℚ)], by decide +kernel⟩

/-- Atom 9: A → 2A ; A + B → A ; A + B → 2B. -/
theorem atom_9 : NondegMultistationary 2 [([1, 0], [2, 0]), ([1, 1], [1, 0]), ([1, 1], [0, 2])] :=
  ⟨[(57/2 : ℚ), (2314/55 : ℚ), (42 : ℚ)], [(1 : ℚ), (42/55 : ℚ)], [(1 : ℚ), (1 : ℚ)],
   [(2 : ℚ), (2/3 : ℚ)], [(1/4 : ℚ), (3/4 : ℚ)], by decide +kernel⟩

/-- Atom 10: A → 2A ; A + B → A ; A + B → B. -/
theorem atom_10 : NondegMultistationary 2 [([1, 0], [2, 0]), ([1, 1], [1, 0]), ([1, 1], [0, 1])] :=
  ⟨[(12/7 : ℚ), (14/15 : ℚ), (85/84 : ℚ)], [(5 : ℚ), (68/5 : ℚ)], [(1 : ℚ), (2 : ℚ)],
   [(10 : ℚ), (6/5 : ℚ)], [(3/2 : ℚ), (4 : ℚ)], by decide +kernel⟩

/-- Atom 11: A → 2A ; A → 2B ; 2B → A. -/
theorem atom_11 : NondegMultistationary 2 [([1, 0], [2, 0]), ([1, 0], [0, 2]), ([0, 2], [1, 0])] :=
  ⟨[(20/11 : ℚ), (39 : ℚ), (14 : ℚ)], [(14/11 : ℚ), (1 : ℚ)], [(1 : ℚ), (3 : ℚ)],
   [(10/3 : ℚ), (3 : ℚ)], [(3/2 : ℚ), (2 : ℚ)], by decide +kernel⟩

/-- Atom 12: A → 2A ; A → B ; 2B → A. -/
theorem atom_12 : NondegMultistationary 2 [([1, 0], [2, 0]), ([1, 0], [0, 1]), ([0, 2], [1, 0])] :=
  ⟨[(25005/4 : ℚ), (19999/2 : ℚ), (14997/16 : ℚ)], [(4999/6 : ℚ), (1 : ℚ)], [(1 : ℚ), (2501 : ℚ)],
   [(2 : ℚ), (8/3 : ℚ)], [(2/3 : ℚ), (4/3 : ℚ)], by decide +kernel⟩

/-- Atom 13: A → B ; A + B → 2A ; A → 2A. -/
theorem atom_13 : NondegMultistationary 2 [([1, 0], [0, 1]), ([1, 1], [2, 0]), ([1, 0], [2, 0])] :=
  ⟨[(36/5 : ℚ), (7/5 : ℚ), (23/11 : ℚ)], [(7/11 : ℚ), (2 : ℚ)], [(1 : ℚ), (1 : ℚ)],
   [(1/3 : ℚ), (3 : ℚ)], [(5/4 : ℚ), (4 : ℚ)], by decide +kernel⟩

/-- Atom 14: A → B ; A → 2A ; 2B → 2A. -/
theorem atom_14 : NondegMultistationary 2 [([1, 0], [0, 1]), ([1, 0], [2, 0]), ([0, 2], [2, 0])] :=
  ⟨[(11 : ℚ), (39/7 : ℚ), (27/32 : ℚ)], [(9/7 : ℚ), (1 : ℚ)], [(1 : ℚ), (4 : ℚ)],
   [(5/4 : ℚ), (2 : ℚ)], [(2/3 : ℚ), (4/3 : ℚ)], by decide +kernel⟩

/-- Atom 15: B → A ; 2A → A + B ; B → 2B. -/
theorem atom_15 : NondegMultistationary 2 [([0, 1], [1, 0]), ([2, 0], [1, 1]), ([0, 1], [0, 2])] :=
  ⟨[(46995/1666 : ℚ), (51/49 : ℚ), (368/17 : ℚ)], [(9/17 : ℚ), (9 : ℚ)], [(27 : ℚ), (1 : ℚ)],
   [(3/2 : ℚ), (3/2 : ℚ)], [(8 : ℚ), (10 : ℚ)], by decide +kernel⟩

end CSTR.AtomsDir
