import CSTR.Nondeg

/-!
# Three-species three-reaction networks found multistationary by Z3 (missed by sampling); not inherited

Each theorem gives explicit rate constants and two different positive steady states,
checked by the Lean kernel.  Catalog ids refer to catalog/classification.json.
-/

namespace CSTR.Catalog3ThreeZ3.Nondeg

/-- Network 724: A ⇄ A + B ; A ⇄ B ; A ⇄ 2C. New: no embedded two-reaction network is multistationary. -/
theorem net_724 : NondegMultistationary 3 [([1, 0, 0], [1, 1, 0]), ([1, 1, 0], [1, 0, 0]), ([1, 0, 0], [0, 1, 0]), ([0, 1, 0], [1, 0, 0]), ([1, 0, 0], [0, 0, 2]), ([0, 0, 2], [1, 0, 0])] :=
  ⟨[(57740689/28656 : ℚ), (1831/1791 : ℚ), (95/16 : ℚ), (16 : ℚ), (387/16 : ℚ), (113/8 : ℚ)], [(1 : ℚ), (1 : ℚ), (1 : ℚ)], [(1 : ℚ), (16039/8 : ℚ), (169/8 : ℚ)],
   [(1 : ℚ), (1 : ℚ), (1 : ℚ)], [(1/8 : ℚ), (257/2048 : ℚ), (1/4 : ℚ)], by decide +kernel⟩

/-- Network 772: A ⇄ A + B ; A ⇄ C ; 2B ⇄ 2C. New: no embedded two-reaction network is multistationary. -/
theorem net_772 : NondegMultistationary 3 [([1, 0, 0], [1, 1, 0]), ([1, 1, 0], [1, 0, 0]), ([1, 0, 0], [0, 0, 1]), ([0, 0, 1], [1, 0, 0]), ([0, 2, 0], [0, 0, 2]), ([0, 0, 2], [0, 2, 0])] :=
  ⟨[(797/9 : ℚ), (5/9 : ℚ), (2 : ℚ), (10 : ℚ), (208/45 : ℚ), (28/45 : ℚ)], [(5/2 : ℚ), (1 : ℚ), (1 : ℚ)], [(21/2 : ℚ), (81 : ℚ), (1 : ℚ)],
   [(1 : ℚ), (1 : ℚ), (1 : ℚ)], [(3/5 : ℚ), (5/8 : ℚ), (1/2 : ℚ)], by decide +kernel⟩

/-- Network 845: A ⇄ A + B ; A ⇄ 2C ; B ⇄ C. New: no embedded two-reaction network is multistationary. -/
theorem net_845 : NondegMultistationary 3 [([1, 0, 0], [1, 1, 0]), ([1, 1, 0], [1, 0, 0]), ([1, 0, 0], [0, 0, 2]), ([0, 0, 2], [1, 0, 0]), ([0, 1, 0], [0, 0, 1]), ([0, 0, 1], [0, 1, 0])] :=
  ⟨[(5113/156 : ℚ), (121/156 : ℚ), (1 : ℚ), (5 : ℚ), (1969/58 : ℚ), (55/58 : ℚ)], [(1 : ℚ), (2 : ℚ), (1 : ℚ)], [(5 : ℚ), (1 : ℚ), (26 : ℚ)],
   [(1 : ℚ), (1 : ℚ), (1 : ℚ)], [(3/8 : ℚ), (75/179 : ℚ), (1/2 : ℚ)], by decide +kernel⟩

end CSTR.Catalog3ThreeZ3.Nondeg
