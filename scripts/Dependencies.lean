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
    [``Strong.David.diamond, ``Strong.David.mark_step, ``Strong.David.Dev.project, ``Strong.David.devReadback, ``Strong.David.Code.unique]
    [``Strong.Minari.confluence, ``Strong.Minari.cut, ``Strong.David.repaired_transfer]
  checkRoute ``Strong.David.diamond
    [``Strong.David.app_beta, ``Strong.David.abs_eta, ``Strong.David.Dev.align,
     ``Strong.David.Dev.sub, ``Strong.David.Dev.fresh, ``Strong.David.mass_block]
    (``Strong.Minari.cut :: endpoints)
  checkRoute ``Strong.David.same_equations
    [``Strong.David.into_aux, ``Strong.David.block_to_br_eta, ``Strong.David.Aux.sound]
    (``Strong.David.diamond :: ``Strong.Minari.cut :: endpoints)
  checkRoute ``Strong.David.repaired_transfer
    [``Strong.David.same_equations, ``Strong.David.mark_zigzag, ``Strong.David.diamond,
     ``Strong.David.devReadback, ``Strong.David.Code.unique, ``Strong.David.Dev.project,
     ``Strong.David.Dev.aux, ``Strong.David.Code.shrink]
    ([``Strong.Minari.cut, ``Strong.David.Peak.not_confluent, ``Strong.David.Peak.not_commute,
      ``Strong.David.Peak.eta43_not_confluent, ``Strong.David.Peak.both_marks_needed] ++ endpoints)
  checkRoute ``Strong.David.Peak.not_commute
    [``Strong.David.Peak.beta_path, ``Strong.David.Peak.eta_path,
     ``Strong.David.Peak.middle_step, ``Strong.David.Peak.normal_right]
    ([``Strong.David.Peak.not_confluent, ``Strong.David.Peak.eta43_not_confluent] ++ endpoints)
  checkRoute ``Strong.David.Peak.both_marks_needed
    [``Strong.David.Peak.to_var, ``Strong.David.Peak.to_other, ``Strong.David.Peak.normal_var, ``Strong.David.Peak.normal_right]
    ([``Strong.David.repaired_transfer, ``Strong.David.Peak.not_confluent,
      ``Strong.David.diamond, ``Strong.Minari.cut] ++ endpoints)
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
  -- The policy fork and numerical bounds require neither conversion nor typing.
  let noTransfer := [``Strong.Step, ``Strong.Converts, ``Strong.Minari.Head,
    ``Strong.JoinCriterion.sound, ``Strong.JoinCriterion.equations, ``Strong.JoinCriterion.Minimum.obstruction, ``Strong.JoinCriterion.expand_simulation,
    ``Strong.JoinCriterion.uniform_confluence, ``Strong.JoinCriterion.three_confluence] ++ direct
  let lower := [``Strong.JoinCriterion.Typing.preserve, ``Strong.JoinCriterion.uniform, ``Strong.JoinCriterion.three] ++ noTransfer
  checkRoute ``Strong.JoinCriterion.Minimum.obstruction_fork
    [``Strong.JoinCriterion.optimize, ``Strong.JoinCriterion.WithBracket.abs, ``Strong.JoinCriterion.WithBracket.app, ``Strong.br_eta, ``Strong.br_fresh] lower
  checkRoute ``Strong.JoinCriterion.minimum_separated
    [``Strong.JoinCriterion.Minimum.guard_step, ``Strong.JoinCriterion.Minimum.obstruction_fork, ``Strong.JoinCriterion.chain_or_test,
     ``Strong.JoinCriterion.chain_or_large_hit, ``Strong.JoinCriterion.Chain.separated] lower
  checkRoute ``Strong.JoinCriterion.minimum_three
    [``Strong.JoinCriterion.minimum_separated, ``Strong.JoinCriterion.Separated.three] lower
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
     ``Strong.JoinCriterion.Frame.cancel, ``Strong.David.block_open,
     ``Strong.JoinCriterion.apply_choice, ``Strong.Choice.fresh]
    (``Strong.Minari.Head :: ``Strong.JoinCriterion.expansion_simulates :: direct)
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
    [``Strong.JoinCriterion.minimum_mass, ``Strong.JoinCriterion.minimum_separated, ``Strong.JoinCriterion.outside_two,
     ``Strong.JoinCriterion.mass_relabel, ``Strong.JoinCriterion.Minimum.obstruction_fork] lower
  checkRoute ``Strong.JoinCriterion.early_S
    [``Strong.JoinCriterion.Minimum.obstruction_fork, ``Strong.JoinCriterion.Typing.incompatible, ``Strong.JoinCriterion.Typing.bracket, ``Strong.JoinCriterion.Typing.preserve]
    (``Strong.JoinCriterion.uniform :: ``Strong.JoinCriterion.minimum_mass :: noTransfer)
  checkRoute ``Strong.JoinCriterion.forced_S
    [``Strong.JoinCriterion.early_S, ``Strong.JoinCriterion.ThreeCover.chain, ``Strong.JoinCriterion.outside_two] (``Strong.JoinCriterion.uniform :: noTransfer)
  checkRoute ``Strong.JoinCriterion.optimal_hits
    [``Strong.JoinCriterion.forced_S, ``Strong.JoinCriterion.only_S, ``Strong.JoinCriterion.Symmetric.fill, ``Strong.JoinCriterion.prefix_relabel, ``Strong.JoinCriterion.all_fresh]
    (``Strong.JoinCriterion.uniform_cover :: noTransfer)
  checkRoute ``Strong.JoinCriterion.three_via_opening
    [``Strong.JoinCriterion.three_from_plain, ``Strong.JoinCriterion.FromPlain.confluence,
     ``Strong.JoinCriterion.three_grow, ``Strong.David.confluence]
    [``Strong.JoinCriterion.three_plain, ``Strong.JoinCriterion.three_confluence,
     ``Strong.JoinCriterion.implement, ``Strong.Minari.confluence]

-- Count reachable project declarations in values, including generated
-- helpers and private names. Exclude the root itself.
run_cmd do
  for root in [``Strong.JoinCriterion.minimum_three, ``Strong.JoinCriterion.minimum_mass,
               ``Strong.JoinCriterion.minimum_orbits, ``Strong.JoinCriterion.uniform_orbits,
               ``Strong.JoinCriterion.uniform_confluence, ``Strong.David.repaired_transfer] do
    let deps ← localDependencies root
    IO.println s!"Project dependencies of {root}: {deps.toList.length - 1}"
