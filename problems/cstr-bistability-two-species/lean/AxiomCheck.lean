import Bistab
import Lean

/-! Axioms used by the whole development.  Every constant of namespace `Bistab` is traversed with its dependencies (each
constant once, including those taken from the package `cstr`), and the file fails if anything beyond `propext`,
`Classical.choice`, `Quot.sound` appears.  Run: `lake env lean AxiomCheck.lean` -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let own := env.constants.fold (init := #[]) fun acc n _ => if (`Bistab).isPrefixOf n then acc.push n else acc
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
  logInfo m!"Bistab: {own.size} constants, {named.size} named theorems; {seen.size} constants visited; axioms {axs}"
  for a in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "axiom not allowed: {a}"

#print axioms Bistab.trace_neg
#print axioms Bistab.states_ne
#print axioms Bistab.Bistable.mono
#print axioms Bistab.BistableEq'.mono
#print axioms Bistab.eq162
#print axioms Bistab.never33
#print axioms Bistab.classification
#print axioms Bistab.classification_eq
#print axioms Bistab.minimal_iff
#print axioms Bistab.antichain
#print axioms Bistab.minimal_sizes
#print axioms Bistab.three_le
#print axioms Bistab.jacobian
#print axioms Bistab.stable_iff
