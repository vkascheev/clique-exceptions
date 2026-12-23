import CliqueExceptions

/-!
Report on the main theorems. The `example`s fix the types: each theorem has exactly the type given in
`CliqueExceptions/Statement.lean`. `#depends_on_open` lists the lemmas proved with `sorry` that a
theorem uses, directly or through other lemmas. An empty list together with the three standard axioms
means that the theorem is fully proved.
-/

open CliqueExceptions Lean Elab Command

example : TwoValues := twoValues
example : ExceptionalOffsetsOrder := exceptionalOffsetsOrder
example : DensityOne := densityOne
example : ExceptionCountOrder := exceptionCountOrder
example : ExceptionalOffsetsConstants := exceptionalOffsetsConstants

/-- The constants of this project reachable from `n` whose own proof contains `sorry`. -/
partial def openLemmas (env : Environment) (n : Name) : StateM (NameSet × NameSet) Unit := do
  if (← get).1.contains n then return
  modify fun s => (s.1.insert n, s.2)
  let some i := env.getModuleIdxFor? n | return
  unless (`CliqueExceptions).isPrefixOf env.header.moduleNames[i.toNat]! do return
  let some c := env.find? n | return
  let used := c.getUsedConstantsAsSet
  if used.contains ``sorryAx then modify fun s => (s.1, s.2.insert n)
  for m in used.toList do openLemmas env m

elab "#depends_on_open " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let (_, s) := (openLemmas (← getEnv) n).run ({}, {})
  let names := s.2.toList.map (fun m => m.components.getLast!.toString)
  logInfo m!"{n.components.getLast!} open: {names.mergeSort}"

#depends_on_open twoValues
#depends_on_open twoValues_iff
#depends_on_open exceptionalOffsetsOrder
#depends_on_open densityOne
#depends_on_open exceptionCountOrder
#depends_on_open exceptionalOffsetsConstants
#depends_on_open upper_finite
#depends_on_open fraction_bound
#depends_on_open construction
#depends_on_open lower_finite
#depends_on_open exceptionCountOrder_of
#depends_on_open densityOne_of

#print axioms twoValues
#print axioms twoValues_iff
#print axioms exceptionalOffsetsOrder
#print axioms densityOne
#print axioms exceptionCountOrder
#print axioms exceptionalOffsetsConstants
#print axioms upper_finite
#print axioms fraction_bound
#print axioms construction
#print axioms lower_finite
#print axioms exceptionCountOrder_of
#print axioms densityOne_of
