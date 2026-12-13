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
  -- The analytic criterion uses Minari's elimination, with no final CR theorem.
  checkRoute ``Strong.JoinCriterion.one_criterion
    [``Strong.JoinCriterion.extract, ``Strong.Minari.iff_conversion, ``Strong.Minari.cut]
    (``Strong.David.diamond :: endpoints)
  checkRoute ``Strong.JoinCriterion.equations
    [``Strong.JoinCriterion.optimize, ``Strong.JoinCriterion.sound]
    (``Strong.Minari.cut :: ``Strong.David.diamond :: endpoints)
  checkRoute ``Strong.JoinCriterion.fails_by_criterion
    [``Strong.JoinCriterion.failed_test, ``Strong.David.same_equations]
    (``Strong.David.Peak.not_confluent :: endpoints)
  checkRoute ``Strong.JoinCriterion.outer_repair
    [``Strong.JoinCriterion.criterion, ``Strong.JoinCriterion.equations,
     ``Strong.JoinCriterion.outer_eta, ``Strong.Minari.cut]
    (``Strong.David.diamond :: endpoints)
  -- The directed simulation itself does not invoke either proof.
  checkRoute ``Strong.JoinCriterion.simulate
    [``Strong.JoinCriterion.simulate_inst, ``Strong.David.br_inst,
     ``Strong.JoinCriterion.optimize, ``Strong.JoinCriterion.reapply]
    (``Strong.Minari.cut :: ``Strong.David.diamond :: endpoints)
  checkRoute ``Strong.JoinCriterion.designated_confluence
    [``Strong.JoinCriterion.simulate, ``Strong.JoinCriterion.designated_one, ``Strong.David.confluence]
    [``Strong.Minari.cut, ``Strong.Minari.confluence, ``Strong.JoinCriterion.criterion]
  -- The S expansion and both bounds are checked separately.
  let direct := [``Strong.Minari.cut, ``Strong.David.diamond,
    ``Strong.JoinCriterion.simulate, ``Strong.JoinCriterion.criterion] ++ endpoints
  checkRoute ``Strong.JoinCriterion.expand_simulation
    [``Strong.JoinCriterion.Frame.cancel, ``Strong.JoinCriterion.Reach.split,
     ``Strong.David.s_first, ``Strong.David.s_second] direct
  checkRoute ``Strong.JoinCriterion.three_simulates
    [``Strong.JoinCriterion.expand_simulation, ``Strong.JoinCriterion.implement,
     ``Strong.JoinCriterion.three_grow, ``Strong.JoinCriterion.three_plain] direct
  checkRoute ``Strong.JoinCriterion.three_confluence
    [``Strong.JoinCriterion.expansion_confluence, ``Strong.JoinCriterion.three_grow,
     ``Strong.David.confluence] [``Strong.Minari.cut, ``Strong.Minari.confluence,
      ``Strong.JoinCriterion.one_name_confluence, ``Strong.JoinCriterion.criterion]
  checkRoute ``Strong.JoinCriterion.minimum_three
    [``Strong.JoinCriterion.Minimum.guard_step, ``Strong.JoinCriterion.Minimum.obstruction,
     ``Strong.JoinCriterion.chain_or_test, ``Strong.JoinCriterion.equations]
    (``Strong.JoinCriterion.three_confluence :: ``Strong.JoinCriterion.expand_simulation :: direct)
  checkRoute ``Strong.JoinCriterion.stalled_not_confluent
    [``Strong.JoinCriterion.stalled_paths, ``Strong.David.Peak.not_confluent]
    (``Strong.JoinCriterion.three_confluence :: direct)
  checkRoute ``Strong.JoinCriterion.tests_do_not_determine_confluence
    [``Strong.JoinCriterion.same_tests, ``Strong.JoinCriterion.three_confluence,
     ``Strong.JoinCriterion.stalled_not_confluent] [``Strong.JoinCriterion.minimum_three]
  -- The general opening argument works even with no plain variable names.
  checkRoute ``Strong.JoinCriterion.FromPlain.simulate
    [``Strong.JoinCriterion.FromPlain.bare, ``Strong.JoinCriterion.FromPlain.partialS,
     ``Strong.JoinCriterion.FromPlain.split, ``Strong.JoinCriterion.Lifting.simulate,
     ``Strong.JoinCriterion.Frame.cancel, ``Strong.David.block_open]
    (``Strong.JoinCriterion.expansion_simulates :: direct)
  checkRoute ``Strong.JoinCriterion.uniform_simulates
    [``Strong.JoinCriterion.FromPlain.simulate, ``Strong.JoinCriterion.uniform_from_plain,
     ``Strong.JoinCriterion.uniform_grow]
    (``Strong.JoinCriterion.three_simulates :: ``Strong.JoinCriterion.implement :: direct)
  checkRoute ``Strong.JoinCriterion.uniform_confluence
    [``Strong.JoinCriterion.FromPlain.confluence, ``Strong.JoinCriterion.uniform_grow,
     ``Strong.David.confluence] [``Strong.Minari.cut, ``Strong.Minari.confluence,
      ``Strong.JoinCriterion.three_confluence, ``Strong.JoinCriterion.one_name_confluence]
  checkRoute ``Strong.JoinCriterion.uniform_orbits
    [``Strong.JoinCriterion.three_exact, ``Strong.JoinCriterion.uniform_exact,
     ``Strong.JoinCriterion.uniform_relabel]
    (``Strong.JoinCriterion.uniform_confluence :: ``Strong.JoinCriterion.minimum_orbits :: direct)
  checkRoute ``Strong.JoinCriterion.infinitely_many_names
    [``Strong.JoinCriterion.all_fresh, ``Strong.JoinCriterion.minimum_three]
    (``Strong.JoinCriterion.uniform_confluence :: ``Strong.JoinCriterion.uniform_orbits :: direct)
  checkRoute ``Strong.JoinCriterion.minimum_orbits
    [``Strong.JoinCriterion.minimum_mass, ``Strong.JoinCriterion.mass_relabel,
     ``Strong.JoinCriterion.chain_or_test, ``Strong.JoinCriterion.Minimum.obstruction]
    (``Strong.JoinCriterion.uniform :: ``Strong.JoinCriterion.three ::
     ``Strong.JoinCriterion.expand_simulation :: direct)
  checkRoute ``Strong.JoinCriterion.three_via_opening
    [``Strong.JoinCriterion.three_from_plain, ``Strong.JoinCriterion.FromPlain.confluence,
     ``Strong.JoinCriterion.three_grow, ``Strong.David.confluence]
    [``Strong.JoinCriterion.three_plain, ``Strong.JoinCriterion.three_confluence,
     ``Strong.JoinCriterion.implement, ``Strong.Minari.confluence]
