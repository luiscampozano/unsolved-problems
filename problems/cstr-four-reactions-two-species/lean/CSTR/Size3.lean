import CSTR.Coverage
import CSTR.W3_1

/-!
# Two species, 3 reversible reactions: the list of witnesses is complete

`all3_j` collects the witness theorems of `W3_j`; `reps3` says that no network is missing.
-/

namespace CSTR.Coverage

def l3_1 : List ℕ := [11, 26, 42, 73, 74, 81, 82, 88, 104, 112, 138, 145, 146, 152, 168, 176, 193, 194, 200, 208, 224, 266, 328, 336, 385, 392, 400, 448, 522, 529, 530, 536, 552, 560, 577, 578, 584, 592, 608, 656, 704, 769, 776, 784, 832, 1034, 1048, 1096, 1104, 1153, 1160, 1168, 1281, 1288, 1537, 1544, 1552, 2058, 2065, 2066, 2072, 2088, 2096, 2113, 2114, 2120, 2128, 2144, 2192, 2240, 2305, 2312, 2320, 2576, 2624, 3073, 3080, 4099, 4106, 4168, 4353]

theorem all3_1 : ∀ s ∈ l3_1, NondegMultistationary 2 (netOf s) := by
  unfold l3_1
  simp only [List.forall_mem_cons]
  exact ⟨W3_1.net_3_2, W3_1.net_3_67, W3_1.net_3_62, W3_1.net_3_27, W3_1.net_3_68, W3_1.net_3_34, W3_1.net_3_75, W3_1.net_3_107, W3_1.net_3_88, W3_1.net_3_95, W3_1.net_3_72, W3_1.net_3_38, W3_1.net_3_78, W3_1.net_3_111, W3_1.net_3_92, W3_1.net_3_98, W3_1.net_3_44, W3_1.net_3_82, W3_1.net_3_117, W3_1.net_3_134, W3_1.net_3_102, W3_1.net_3_69, W3_1.net_3_114, W3_1.net_3_132, W3_1.net_3_49, W3_1.net_3_121, W3_1.net_3_137, W3_1.net_3_145, W3_1.net_3_73, W3_1.net_3_39, W3_1.net_3_79, W3_1.net_3_112, W3_1.net_3_93, W3_1.net_3_99, W3_1.net_3_45, W3_1.net_3_83, W3_1.net_3_118, W3_1.net_3_135, W3_1.net_3_103, W3_1.net_3_142, W3_1.net_3_147, W3_1.net_3_50, W3_1.net_3_122, W3_1.net_3_138, W3_1.net_3_146, W3_1.net_3_70, W3_1.net_3_109, W3_1.net_3_115, W3_1.net_3_133, W3_1.net_3_53, W3_1.net_3_124, W3_1.net_3_140, W3_1.net_3_47, W3_1.net_3_120, W3_1.net_3_54, W3_1.net_3_125, W3_1.net_3_141, W3_1.net_3_74, W3_1.net_3_40, W3_1.net_3_80, W3_1.net_3_113, W3_1.net_3_94, W3_1.net_3_100, W3_1.net_3_46, W3_1.net_3_84, W3_1.net_3_119, W3_1.net_3_136, W3_1.net_3_104, W3_1.net_3_143, W3_1.net_3_148, W3_1.net_3_51, W3_1.net_3_123, W3_1.net_3_139, W3_1.net_3_144, W3_1.net_3_149, W3_1.net_3_55, W3_1.net_3_126, W3_1.net_3_7, W3_1.net_3_71, W3_1.net_3_116, W3_1.net_3_48, fun _ h => absurd h List.not_mem_nil⟩

theorem reps3 : reps 3 = l3_1 := by
  decide +kernel

theorem ms3 : ∀ s ∈ reps 3, NondegMultistationary 2 (netOf s) := by
  rw [reps3]
  intro s h
  exact all3_1 s h

/-- 81 networks up to exchanging `A` and `B`. -/
theorem count3 : (reps 3).length = 81 := by rw [reps3]; decide +kernel

/-- There are 151 networks on exactly two species with 3 reversible reactions. -/
theorem total3 : (nets 3).length = 151 := by decide +kernel

end CSTR.Coverage
