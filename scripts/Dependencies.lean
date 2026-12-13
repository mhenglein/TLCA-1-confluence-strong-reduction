import Lean
import Strong

/- This reads the elaborated proof terms. It is separate from the library. -/
open Lean

def localDependencies (root : Name) : Elab.Command.CommandElabM NameSet := do
  let env := (← getEnv).checked.get
  let mut seen : NameSet := {}
  let mut todo := #[root]
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "missing constant {n}"
    let some value := ci.value? (allowOpaque := true) | continue
    for m in value.getUsedConstants do
      if (`Strong).isPrefixOf m || (`_private.Strong).isPrefixOf m then todo := todo.push m
  return seen

def checkRoute (root : Name) (required excluded : List Name) : Elab.Command.CommandElabM Unit := do
  let deps ← localDependencies root
  for n in required do
    unless deps.contains n do throwError "{root} no longer uses {n}"
  for n in excluded do
    if deps.contains n then throwError "{root} unexpectedly uses {n}"

run_cmd do
  let endpoints := [``Strong.David.confluence, ``Strong.Minari.confluence]
  checkRoute ``Strong.Minari.confluence
    [``Strong.Minari.cut, ``Strong.Minari.J.extract, ``Strong.Minari.invert, ``Strong.Minari.Head.factor]
    [``Strong.David.confluence, ``Strong.David.diamond]
  checkRoute ``Strong.David.confluence
    [``Strong.David.diamond, ``Strong.David.mark_step, ``Strong.David.Dev.project]
    [``Strong.Minari.confluence, ``Strong.Minari.cut]
  checkRoute ``Strong.David.same_equations [``Strong.David.Aux.sound]
    (``Strong.David.diamond :: ``Strong.Minari.cut :: endpoints)
  checkRoute ``Strong.David.confluence_via_auxiliary
    [``Strong.David.repaired_transfer, ``Strong.David.same_equations,
     ``Strong.David.Dev.aux, ``Strong.David.Code.shrink, ``Strong.David.diamond] endpoints
  checkRoute ``Strong.mixed_join [``Strong.David.confluence] [``Strong.Minari.confluence]
  checkRoute ``Strong.auxiliary_strong_join [``Strong.Minari.confluence] [``Strong.David.confluence]
