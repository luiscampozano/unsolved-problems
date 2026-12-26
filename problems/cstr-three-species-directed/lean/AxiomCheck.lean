import CSTR3
import Lean

/-! Axioms used by the whole development.  Every constant of namespace `CSTR3` is traversed with its dependencies
(each constant once), and the file fails if anything beyond `propext`, `Classical.choice`, `Quot.sound` appears.
Run: `lake env lean AxiomCheck.lean` -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let own := env.constants.fold (init := #[]) fun acc n _ => if (`CSTR3).isPrefixOf n then acc.push n else acc
  let isThm := fun n => match env.find? n with | some (.thmInfo _) => true | _ => false
  let mut todo := own
  let mut seen : NameSet := {}
  let mut axs : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | some c =>
      if c matches .axiomInfo _ then axs := axs.push n
      for m in c.getUsedConstantsAsSet do unless seen.contains m do todo := todo.push m
    | none => throwError "unknown constant {n}"
  let named := own.filter fun n => isThm n && !n.isInternalDetail
  logInfo m!"CSTR3: {own.size} constants, {named.size} named theorems; {seen.size} constants visited; axioms {axs}"
  for a in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "axiom not allowed: {a}"

#print axioms CSTR3.isRx_iff
#print axioms CSTR3.rx_length
#print axioms CSTR3.ms_of_hasAtom
#print axioms CSTR3.not_ms_of_not_hasAtom
#print axioms CSTR3.classification
#print axioms CSTR3.MS.mono
#print axioms CSTR3.minimal_iff
#print axioms CSTR3.atom_minimal
#print axioms CSTR3.atom_distinct
#print axioms CSTR3.atom_ms
#print axioms CSTR3.size_table
#print axioms CSTR3.Bistable.ms
#print axioms CSTR3.stable_of_hur
#print axioms CSTR3.bistable_atoms
#print axioms CSTR3.bistIdx_count
#print axioms CSTR3.bist_sizes
#print axioms CSTR3.jac_hasDerivAt
#print axioms CSTR3.not_bistable_of_one_source
#print axioms CSTR3.not_bistable_atoms
#print axioms CSTR3.oneSrc_count
#print axioms CSTR3.bistable_two_reactions
#print axioms CSTR3.two_bist
#print axioms CSTR3.KB.not_bistable_113
#print axioms CSTR3.not_bistable_cones
#print axioms CSTR3.partition
#print axioms CSTR3.bistable_iff
#print axioms CSTR3.Bistable.perm
#print axioms CSTR3.bistable_two_iff
#print axioms CSTR3.KB.push
#print axioms CSTR3.KB.uncoincide
#print axioms CSTR3.KB.SB.mono
#print axioms CSTR3.KB.flat
#print axioms CSTR3.KB.fam1
#print axioms CSTR3.KB.fam2
#print axioms CSTR3.bistable_of_min2
#print axioms CSTR3.bistable_three_iff
#print axioms CSTR3.minimal_three_iff
#print axioms CSTR3.min3_count
#print axioms CSTR3.min3_distinct
#print axioms CSTR3.min4_count
#print axioms CSTR3.min4_minimal
#print axioms CSTR3.min4_distinct
#print axioms CSTR3.mid4_count
#print axioms CSTR3.not_bistable_mid4
#print axioms CSTR3.poly4_count
#print axioms CSTR3.not_bistable_poly4
#print axioms CSTR3.Mid.not_bistable_mid
