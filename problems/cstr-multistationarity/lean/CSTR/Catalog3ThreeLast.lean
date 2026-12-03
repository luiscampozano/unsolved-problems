import CSTR.Basic

/-!
# The last two three-species networks with explicit witnesses (911 and 1103)

These two were multistationary only by inheritance (Joshi–Shiu), which is not formalized here. Each theorem
gives explicit rate constants, inflows, outflows and two different positive steady states, checked by the
Lean kernel. Found by a linear program in (k, u, d) for fixed points x ≠ y (scripts/hand_witness/lpwit.py),
then made exact over ℚ.
-/

namespace CSTR.Catalog3ThreeLast

/-- Network 911: A ⇄ B ; 2A ⇄ A + C ; 2A ⇄ 2B. -/
theorem net_911 : Multistationary 3 [([1, 0, 0], [0, 1, 0]), ([0, 1, 0], [1, 0, 0]), ([2, 0, 0], [1, 0, 1]), ([1, 0, 1], [2, 0, 0]), ([2, 0, 0], [0, 2, 0]), ([0, 2, 0], [2, 0, 0])] :=
  ⟨[(1 : ℚ), (3853/302379 : ℚ), (3853/302379 : ℚ), (201553/987843 : ℚ), (3853/302379 : ℚ), (68587/831947 : ℚ)], [(20632305638348768943038749/1616963594595929810427445248 : ℚ), (891113503608937747/69990486576637935616 : ℚ), (230566006157135334209/410099925922162409472 : ℚ)], [(592405134441947867903/46443117951399638396928 : ℚ), (22634961239841101/273400338189991936 : ℚ), (173363946719927147/400488208908361728 : ℚ)],
   [(467/4096 : ℚ), (325/512 : ℚ), (2525/2048 : ℚ)], [(1397/2048 : ℚ), (461/256 : ℚ), (1017/1024 : ℚ)], by decide +kernel⟩

/-- Network 1103: A ⇄ 2A ; B ⇄ B + C ; B + C ⇄ 2C (A is decoupled, so both states share A). -/
theorem net_1103 : Multistationary 3 [([1, 0, 0], [2, 0, 0]), ([2, 0, 0], [1, 0, 0]), ([0, 1, 0], [0, 1, 1]), ([0, 1, 1], [0, 1, 0]), ([0, 1, 1], [0, 0, 2]), ([0, 0, 2], [0, 1, 1])] :=
  ⟨[(1 : ℚ), (620714/963367 : ℚ), (267549/998594 : ℚ), (14846/870375 : ℚ), (14846/870375 : ℚ), (131467/818996 : ℚ)], [(13323531234202971/13321531359232000 : ℚ), (4456710738628372108003/261236360959378849792000 : ℚ), (226490706440928592341/13330100810210036678656 : ℚ)], [(14846/870375 : ℚ), (297199028409668849/7972301054668544000 : ℚ), (203405496314557013/203401196444855296 : ℚ)],
   [(2277/1024 : ℚ), (67669/4096 : ℚ), (12285/4096 : ℚ)], [(2277/1024 : ℚ), (1069/2048 : ℚ), (627/4096 : ℚ)], by decide +kernel⟩

end CSTR.Catalog3ThreeLast
