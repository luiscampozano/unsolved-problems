import CSTR.AllSizes

/-!
# The table of sizes

For each number `r` of reversible reactions, up to exchanging `A` and `B` and using both species: all the networks, the
multistationary ones (`hasMin`, see `classification`) and the ones with at most one positive steady state.
-/

namespace CSTR.Coverage

/-- The networks with `r` reactions, on both species, that contain a minimal one. -/
def multi (r : ℕ) : List ℕ := (nets r).filter hasMin

theorem size_table : ((List.range 14).map fun r => ((nets r).length, (multi r).length, (uniq r).length)) =
    [(0, 0, 0), (6, 0, 6), (42, 9, 33), (151, 81, 70), (370, 294, 76), (661, 615, 46), (878, 864, 14), (878, 876, 2),
     (661, 661, 0), (370, 370, 0), (151, 151, 0), (43, 43, 0), (8, 8, 0), (1, 1, 0)] := by decide +kernel

end CSTR.Coverage
