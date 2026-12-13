import Strong

/- Public statements are restated here so changes in hypotheses fail the check. -/
open Strong Strong.Term

example : ∀ {t a b : Term}, Red t a → Red t b → ∃ d, Red a d ∧ Red b d :=
  David.confluence
example : ∀ {t a b : Term}, Red t a → Red t b → ∃ d, Red a d ∧ Red b d :=
  Minari.confluence
example : ∀ {a b : Term}, Minari.WithCut a b → ∃ n : Nat, Minari.J n a b :=
  Minari.eliminate
example : ∀ {a b : Term}, Minari.Analytic a b ↔ David.Joined (David.mark a) (David.mark b) :=
  agreement
example : ∀ {a b : Term}, Converts Step a b ↔ Converts (David.Aux true) a b :=
  David.same_equations
example : ¬ Confluent (David.Aux true) := David.Peak.not_confluent
example : ¬ David.Commute David.Beta David.Eta43 := David.Peak.not_commute
example : ¬ David.Labels.Lemma24 := David.Labels.not_lemma24
example : ¬ David.Labels.Lemma38 := David.Labels.not_lemma38
example : ∀ {t a b : Term}, Star Mixed t a → Star Mixed t b → ∃ d, Red a d ∧ Red b d :=
  mixed_join
example : Confluent Flexible := flexible_confluence
example : Confluent Mixed := mixed_confluence

example : ∀ {a b}, Textbook.Derives a b ↔ Red a b := Textbook.exact_relation
example : ¬ Confluent David.Eta43 := David.Peak.eta43_not_confluent
example : ∀ {a b}, David.Dev a b → Star (David.Aux true) a b := David.Dev.aux
example : ∀ {a b}, Converts (David.Aux true) a b →
    ∃ d, Red a d ∧ Red b d ∧ Star (David.Aux true) (David.mark a) d ∧
      Star (David.Aux true) (David.mark b) d := David.repaired_transfer
example : Confluent Step := David.confluence_via_auxiliary

open David.Labels in
example : ∀ {i j x y u v t w}, Bracket i y u t → Bracket j x v w → Sub t w →
    Sub t v ∨ (i = j ∧ Sub (rename y x u) v) := subterm_renamed
open David.Labels in
example : ∀ {a b}, MarkStep a b →
    ∃ u v, Star Fold (erase a) u ∧ David.Beta u v ∧ Star Fold (erase b) v :=
  erase_after_folds

-- A join always uses one fixed directed relation on both sides.
section
open Strong.JoinCriterion
variable {R : Term → Term → Prop} {B : Nat → Term → Term}

example : Basis R → (∀ {a b}, R a b → Converts Step a b) →
    (FreshTest R ↔ (Confluent R ∧ ∀ {a b}, Converts R a b ↔ Converts Step a b)) := criterion
example : Basis R → (∀ {a b}, R a b → Converts Step a b) →
    (OneFresh R ↔ (Confluent R ∧ ∀ {a b}, Converts R a b ↔ Converts Step a b)) := one_criterion
example : Basis R → (∀ {a b}, Converts R a b ↔ Converts Step a b) →
    (Confluent R ↔ FreshTest R) := same_theory
example : ∀ {a b}, WithBracket David.block a b ↔ David.Aux true a b := original
example : ¬ FreshTest (David.Aux true) := failed_test
example : ¬ Confluent (David.Aux true) := fails_by_criterion
example : (∀ x a, Choice x a (B x a)) →
    ∀ {a b}, Converts (WithBracket B) a b ↔ Converts Step a b := equations
example : (∀ x a, Choice x a (B x a)) →
    (Confluent (WithBracket B) ↔ FreshTest (WithBracket B)) := policy_criterion
example : Confluent (WithBracket outer) ∧
    ∀ {a b}, Converts (WithBracket outer) a b ↔ Converts Step a b := outer_repair
example : Star (WithBracket outer) (S ◇ (K ◇ I) ◇ var 0) (var 0) := repaired_example
example : (∀ x a, Choice x a (B x a)) →
    (∀ f, ∃ x, occ x f = false ∧ B x (f ◇ var x) = f) →
    ∀ {a b}, Step a b → Star (WithBracket B) a b := simulate
example : (∀ x a, Choice x a (B x a)) →
    (∀ f, ∃ x, occ x f = false ∧ B x (f ◇ var x) = f) →
    Confluent (WithBracket B) := one_name_confluence
example : Confluent (WithBracket designated) := designated_confluence
example : ¬ ∃ x, designated x (exampleSource ◇ var x) = exampleSource ∧
    designated x (var 0 ◇ var x) = var 0 := no_shared_name
example : Star (WithBracket designated) (S ◇ (K ◇ I) ◇ (K ◇ var 0 ◇ var 1))
    (S ◇ (K ◇ var 0) ◇ I) ∧ WithBracket designated (S ◇ (K ◇ var 0) ◇ I) (var 0) :=
  different_names
end

-- Hit counts exact root outputs on fresh names, not internal optimizations.
section
open Strong.JoinCriterion
variable {A : Nat → Term → Term}

example : ∀ {u v}, Step u v → Reach u v := expand_simulation
example : (∀ n, ∃ z, n ≤ z ∧ ∀ t, A z t = David.block z t) →
    Star (WithBracket A) S David.sMark →
    ∀ {u v}, Step u v → Star (WithBracket A) u v := expansion_simulates
example : Allowed A → PlainNames A → Star (WithBracket A) S David.sMark →
    Confluent (WithBracket A) := expansion_confluence
example : ∀ x t, Choice x t (three x t) := three_ok
example : S ≠ David.sMark ∧ WithBracket three S David.sMark ∧
    Star (WithBracket three) David.sMark S := three_cycle
example : ∀ {u v}, Step u v → Star (WithBracket three) u v := three_simulates
example : Confluent (WithBracket three) := three_confluence
example : ¬ (∀ f, ∃ x, occ x f = false ∧ three x (f ◇ var x) = f) := three_not_one
example : ∀ {f x}, (occ x f = false ∧ three x (f ◇ var x) = f) ↔
    (f = S ∧ x = 0) ∨ (f = S ◇ var 0 ∧ x = 1) ∨
    (f = S ◇ var 0 ◇ var 1 ∧ x = 2) := three_exact
example : (∀ x, ¬ Hit three (S ◇ (K ◇ I)) x) ∧
    Star (WithBracket three) (S ◇ (K ◇ I)) I := no_test_but_reduces
example : ∀ v, Red (S ◇ (K ◇ (K ◇ v))) (K ◇ (K ◇ v)) := Minimum.obstruction
example : Allowed A → Confluent (WithBracket A) → ∀ n,
    (∀ f x, Hit A f x → bound f ≤ n ∨ x ≤ n) →
    ∃ H x y z, (H = S ∨ H = K) ∧ Hit A H x ∧ Hit A (H ◇ var x) y ∧
      Hit A (H ◇ var x ◇ var y) z := bounded_chain
example : (∀ x t, Choice x t (A x t)) → Confluent (WithBracket A) →
    ∃ f g h x y z,
      (occ x f = false ∧ A x (f ◇ var x) = f) ∧
      (occ y g = false ∧ A y (g ◇ var y) = g) ∧
      (occ z h = false ∧ A z (h ◇ var z) = h) ∧
      (f ≠ g ∧ f ≠ h ∧ g ≠ h) ∧ (x ≠ y ∧ x ≠ z ∧ y ≠ z) := minimum_three
example : ∀ {u v}, Star (WithBracket stalled) u v ↔ Star (David.Aux true) u v := stalled_paths
example : ∃ B D, Allowed B ∧ Allowed D ∧ (∀ x f, B x (f ◇ var x) = D x (f ◇ var x)) ∧
    Confluent (WithBracket B) ∧ ¬ Confluent (WithBracket D) := tests_do_not_determine_confluence
end

-- The verifier compares every line with the exact expected set.
#print axioms Strong.Step
#print axioms Strong.br
#print axioms Strong.Confluent
#print axioms Strong.David.Aux
#print axioms Strong.David.Labels.not_lemma24
#print axioms Strong.David.Labels.not_lemma38
#print axioms Strong.David.Labels.no_erased_path
#print axioms Strong.David.Peak.not_commute
#print axioms Strong.David.Peak.not_confluent
#print axioms Strong.David.Peak.strong_join
#print axioms Strong.David.same_equations
#print axioms Strong.David.Code.unique
#print axioms Strong.David.Dev.map
#print axioms Strong.David.Dev.project
#print axioms Strong.David.diamond
#print axioms Strong.David.devConfluent
#print axioms Strong.David.confluence
#print axioms Strong.Minari.Head.factor
#print axioms Strong.Minari.J.parSubst
#print axioms Strong.Minari.J.extract
#print axioms Strong.Minari.invert
#print axioms Strong.Minari.replacement
#print axioms Strong.Minari.cut
#print axioms Strong.Minari.eliminate
#print axioms Strong.Minari.confluence
#print axioms Strong.Minari.iff_conversion
#print axioms Strong.agreement
#print axioms Strong.Choice.optimize
#print axioms Strong.common_reduct
#print axioms Strong.auxiliary_strong_join
#print axioms Strong.flexible_confluence
#print axioms Strong.mixed_join
#print axioms Strong.mixed_confluence
#print axioms Strong.sandwich
#print axioms Strong.Examples.worked
#print axioms Strong.Examples.choices
#print axioms Strong.Minari.J.toFull
#print axioms Strong.Minari.WithCut.extract
#print axioms Strong.Minari.step_analytic
#print axioms Strong.David.mark_step
#print axioms Strong.David.Aux.sound
#print axioms Strong.Flexible.sound
#print axioms Strong.David.Peak.beta_path
#print axioms Strong.David.Peak.eta_path
#print axioms Strong.Textbook.exact_relation
#print axioms Strong.Textbook.byMinari
#print axioms Strong.Textbook.byDevelopments
#print axioms Strong.David.Labels.subterm_renamed
#print axioms Strong.David.Labels.Bracket.collapse
#print axioms Strong.David.Labels.erase_after_folds
#print axioms Strong.David.Labels.erase_join
#print axioms Strong.David.Peak.eta43_not_confluent
#print axioms Strong.David.Code.shrink
#print axioms Strong.David.Dev.aux
#print axioms Strong.David.repaired_transfer
#print axioms Strong.David.confluence_via_auxiliary
#print axioms Strong.JoinCriterion.Basis
#print axioms Strong.JoinCriterion.FreshTest
#print axioms Strong.JoinCriterion.OneFresh
#print axioms Strong.JoinCriterion.extract
#print axioms Strong.JoinCriterion.one_criterion
#print axioms Strong.JoinCriterion.criterion
#print axioms Strong.JoinCriterion.same_theory
#print axioms Strong.JoinCriterion.failed_test
#print axioms Strong.JoinCriterion.fails_by_criterion
#print axioms Strong.JoinCriterion.WithBracket
#print axioms Strong.JoinCriterion.original
#print axioms Strong.JoinCriterion.optimize
#print axioms Strong.JoinCriterion.equations
#print axioms Strong.JoinCriterion.policy_criterion
#print axioms Strong.JoinCriterion.policy
#print axioms Strong.JoinCriterion.outer_repair
#print axioms Strong.JoinCriterion.distinct
#print axioms Strong.JoinCriterion.repaired_example
#print axioms Strong.JoinCriterion.OneName
#print axioms Strong.JoinCriterion.simulate_inst
#print axioms Strong.JoinCriterion.simulate
#print axioms Strong.JoinCriterion.outer_simulates
#print axioms Strong.JoinCriterion.one_name_confluence
#print axioms Strong.JoinCriterion.designated_one
#print axioms Strong.JoinCriterion.designated_confluence
#print axioms Strong.JoinCriterion.no_shared_name
#print axioms Strong.JoinCriterion.different_names
#print axioms Strong.JoinCriterion.Reach
#print axioms Strong.JoinCriterion.Frame
#print axioms Strong.JoinCriterion.Frame.cancel
#print axioms Strong.JoinCriterion.Reach.second
#print axioms Strong.JoinCriterion.expand_simulation
#print axioms Strong.JoinCriterion.PlainNames
#print axioms Strong.JoinCriterion.Hit
#print axioms Strong.JoinCriterion.three
#print axioms Strong.JoinCriterion.three_ok
#print axioms Strong.JoinCriterion.three_plain
#print axioms Strong.JoinCriterion.three_grow
#print axioms Strong.JoinCriterion.three_exact
#print axioms Strong.JoinCriterion.three_not_one
#print axioms Strong.JoinCriterion.three_cycle
#print axioms Strong.JoinCriterion.no_test_but_reduces
#print axioms Strong.JoinCriterion.plain_aux
#print axioms Strong.JoinCriterion.implement
#print axioms Strong.JoinCriterion.expansion_simulates
#print axioms Strong.JoinCriterion.expansion_confluence
#print axioms Strong.JoinCriterion.three_simulates
#print axioms Strong.JoinCriterion.three_confluence
#print axioms Strong.JoinCriterion.Chain
#print axioms Strong.JoinCriterion.HasThree
#print axioms Strong.JoinCriterion.Minimum.Variables.inert
#print axioms Strong.JoinCriterion.Minimum.guard_step
#print axioms Strong.JoinCriterion.Minimum.slice_step
#print axioms Strong.JoinCriterion.Minimum.obstruction
#print axioms Strong.JoinCriterion.chain_or_test
#print axioms Strong.JoinCriterion.chain_or_large
#print axioms Strong.JoinCriterion.bounded_chain
#print axioms Strong.JoinCriterion.minimum_three
#print axioms Strong.JoinCriterion.stalled_ok
#print axioms Strong.JoinCriterion.same_tests
#print axioms Strong.JoinCriterion.stalled_exact
#print axioms Strong.JoinCriterion.stalled_paths
#print axioms Strong.JoinCriterion.stalled_not_confluent
#print axioms Strong.JoinCriterion.tests_do_not_determine_confluence
