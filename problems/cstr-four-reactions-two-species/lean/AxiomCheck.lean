import CSTR
import Lean

/-! Axioms used by the whole development.  Every constant of namespace `CSTR` is traversed with its dependencies
(each constant once), and the file fails if anything beyond `propext`, `Classical.choice`, `Quot.sound` appears.
Run: `lake env lean AxiomCheck.lean` -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let own := env.constants.fold (init := #[]) fun acc n _ => if (`CSTR).isPrefixOf n then acc.push n else acc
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
  logInfo m!"CSTR: {own.size} constants, {named.size} named theorems; {seen.size} constants visited; axioms {axs}"
  for a in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "axiom not allowed: {a}"

#print axioms CSTR.Coverage.multistationary_of_hasMin
#print axioms CSTR.Coverage.pairs_complete
#print axioms CSTR.Coverage.total4
#print axioms CSTR.Coverage.count4
#print axioms CSTR.NondegMultistationary.toMultistationary
#print axioms CSTR.Exchange.core
#print axioms CSTR.Unique8.atmostone_family
#print axioms CSTR.Unique8.atmostone_4_349
#print axioms CSTR.TwoTanks.no_second_state
#print axioms CSTR.TwoTanks.unique_of_weights
#print axioms CSTR.Unique4.atmostone_4_0
#print axioms CSTR.Coverage.unique_of_not_hasMin
#print axioms CSTR.Coverage.classification
#print axioms CSTR.Coverage.dirs_complete
#print axioms CSTR.Coverage.StrongMS.mono
#print axioms CSTR.Coverage.unique_of_not_hasAtom
#print axioms CSTR.Coverage.classification_dir
#print axioms CSTR.Coverage.atoms_minimal
#print axioms CSTR.Coverage.minimal_iff
#print axioms CSTR.Coverage.atoms_species
#print axioms CSTR.Coverage.reversible_minimal
#print axioms CSTR.Coverage.minimal_sizes
#print axioms CSTR.Coverage.jacR_hasDerivAt
#print axioms CSTR.Coverage.classification_nondeg
#print axioms CSTR.Coverage.hasMin_iff_hasAtom
#print axioms CSTR.Coverage.size_table
