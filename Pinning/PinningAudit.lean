import Lean

open Lean Elab Command

/-- Check the declared theorem and reject any transitive axiom outside the project's allowlist. -/
elab "#check_certificate " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let .thmInfo _ ← getConstInfo name | throwErrorAt id "expected a theorem"
  let axioms ← collectAxioms name
  for ax in axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwErrorAt id "unexpected axiom {ax} in {name}"

