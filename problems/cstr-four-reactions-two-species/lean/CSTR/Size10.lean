import CSTR.Coverage
import CSTR.W10_1
import CSTR.W10_2

/-!
# Two species, 10 reversible reactions: the list of witnesses is complete

`all10_j` collects the witness theorems of `W10_j`; `reps10` says that no network is missing.
-/

namespace CSTR.Coverage

def l10_1 : List ℕ := [1023, 1535, 1791, 1919, 1983, 2015, 2031, 2039, 2043, 2045, 2559, 2815, 2943, 3007, 3039, 3055, 3063, 3067, 3069, 3327, 3455, 3519, 3551, 3567, 3575, 3579, 3581, 3711, 3775, 3807, 3823, 3831, 3835, 3837, 3903, 3935, 3951, 3963, 3965, 3999, 4015, 4027, 4029, 4047, 4055, 4059, 4061, 4075, 4077, 4083, 4085, 4089, 4090, 4607, 4863, 4991, 5055, 5087, 5103, 5115, 5117, 5375, 5503, 5599, 5627, 5629, 5759, 5823, 5855, 5883, 5885, 5983, 6011, 6013, 6075, 6107, 6109, 6123, 6131, 6137, 6138, 6399, 6527, 6591, 6623, 6639, 6651, 6653, 6783, 6847]

theorem all10_1 : ∀ s ∈ l10_1, NondegMultistationary 2 (netOf s) := by
  unfold l10_1
  simp only [List.forall_mem_cons]
  exact ⟨W10_1.net_10_7, W10_1.net_10_1, W10_1.net_10_13, W10_1.net_10_2, W10_1.net_10_20, W10_1.net_10_46, W10_1.net_10_31, W10_1.net_10_40, W10_1.net_10_67, W10_1.net_10_111, W10_1.net_10_8, W10_1.net_10_19, W10_1.net_10_9, W10_1.net_10_26, W10_1.net_10_52, W10_1.net_10_36, W10_1.net_10_42, W10_1.net_10_73, W10_1.net_10_117, W10_1.net_10_14, W10_1.net_10_3, W10_1.net_10_21, W10_1.net_10_47, W10_1.net_10_32, W10_1.net_10_41, W10_1.net_10_68, W10_1.net_10_112, W10_1.net_10_15, W10_1.net_10_29, W10_1.net_10_56, W10_1.net_10_37, W10_1.net_10_43, W10_1.net_10_77, W10_1.net_10_121, W10_1.net_10_22, W10_1.net_10_48, W10_1.net_10_33, W10_1.net_10_69, W10_1.net_10_113, W10_1.net_10_58, W10_1.net_10_39, W10_1.net_10_82, W10_1.net_10_123, W10_1.net_10_61, W10_1.net_10_63, W10_1.net_10_103, W10_1.net_10_131, W10_1.net_10_88, W10_1.net_10_126, W10_1.net_10_95, W10_1.net_10_128, W10_1.net_10_137, W10_1.net_10_146, W10_1.net_10_4, W10_1.net_10_16, W10_1.net_10_5, W10_1.net_10_23, W10_1.net_10_49, W10_1.net_10_34, W10_1.net_10_70, W10_1.net_10_114, W10_1.net_10_10, W10_1.net_10_0, W10_1.net_10_44, W10_1.net_10_64, W10_1.net_10_109, W10_1.net_10_11, W10_1.net_10_27, W10_1.net_10_53, W10_1.net_10_74, W10_1.net_10_118, W10_1.net_10_45, W10_1.net_10_65, W10_1.net_10_110, W10_1.net_10_79, W10_1.net_10_100, W10_1.net_10_129, W10_1.net_10_85, W10_1.net_10_92, W10_1.net_10_134, W10_1.net_10_144, W10_1.net_10_17, W10_1.net_10_6, W10_1.net_10_24, W10_1.net_10_50, W10_1.net_10_35, W10_1.net_10_71, W10_1.net_10_115, W10_1.net_10_18, W10_1.net_10_30, fun _ h => absurd h List.not_mem_nil⟩

def l10_2 : List ℕ := [6879, 6895, 6907, 6909, 6975, 7007, 7035, 7037, 7071, 7099, 7101, 7119, 7131, 7133, 7147, 7149, 7155, 7161, 7162, 7295, 7359, 7391, 7419, 7421, 7547, 7611, 7643, 7645, 7659, 7667, 7673, 7674, 7775, 7803, 7805, 7839, 7867, 7869, 7899, 7901, 7915, 7923, 7929, 7930, 7995, 8027, 8043, 8051, 8057, 8091, 8107, 8115, 8121, 8139, 8147, 8153, 8154, 8163, 8169, 8177, 8184]

theorem all10_2 : ∀ s ∈ l10_2, NondegMultistationary 2 (netOf s) := by
  unfold l10_2
  simp only [List.forall_mem_cons]
  exact ⟨W10_2.net_10_57, W10_2.net_10_38, W10_2.net_10_78, W10_2.net_10_122, W10_2.net_10_25, W10_2.net_10_51, W10_2.net_10_72, W10_2.net_10_116, W10_2.net_10_59, W10_2.net_10_83, W10_2.net_10_124, W10_2.net_10_62, W10_2.net_10_104, W10_2.net_10_132, W10_2.net_10_89, W10_2.net_10_127, W10_2.net_10_96, W10_2.net_10_138, W10_2.net_10_147, W10_2.net_10_12, W10_2.net_10_28, W10_2.net_10_54, W10_2.net_10_75, W10_2.net_10_119, W10_2.net_10_66, W10_2.net_10_80, W10_2.net_10_101, W10_2.net_10_130, W10_2.net_10_86, W10_2.net_10_93, W10_2.net_10_135, W10_2.net_10_145, W10_2.net_10_55, W10_2.net_10_76, W10_2.net_10_120, W10_2.net_10_60, W10_2.net_10_84, W10_2.net_10_125, W10_2.net_10_105, W10_2.net_10_133, W10_2.net_10_90, W10_2.net_10_97, W10_2.net_10_139, W10_2.net_10_148, W10_2.net_10_81, W10_2.net_10_102, W10_2.net_10_87, W10_2.net_10_94, W10_2.net_10_136, W10_2.net_10_106, W10_2.net_10_91, W10_2.net_10_98, W10_2.net_10_140, W10_2.net_10_107, W10_2.net_10_108, W10_2.net_10_143, W10_2.net_10_149, W10_2.net_10_99, W10_2.net_10_141, W10_2.net_10_142, W10_2.net_10_150, fun _ h => absurd h List.not_mem_nil⟩

theorem reps10 : reps 10 = l10_1 ++ l10_2 := by
  decide +kernel

theorem ms10 : ∀ s ∈ reps 10, NondegMultistationary 2 (netOf s) := by
  rw [reps10]
  simp only [List.mem_append]
  intro s h
  rcases h with h | h
  · exact all10_1 s h
  · exact all10_2 s h

/-- 151 networks up to exchanging `A` and `B`. -/
theorem count10 : (reps 10).length = 151 := by rw [reps10]; decide +kernel

/-- There are 151 networks on exactly two species with 10 reversible reactions. -/
theorem total10 : (nets 10).length = 151 := by decide +kernel

end CSTR.Coverage
