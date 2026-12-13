# TLCA Problem 1. Confluence of strong reduction

**Both Lean proofs establish confluence of the same combinatory βη-strong reduction.** One specializes Pierluigi Minari's analytic proof. The other repairs René David's development argument. Neither assumes confluence of the lambda calculus.

| Paper | PDF | Editable LaTeX | Online text |
|---|---|---|---|
| Two direct proofs of confluence for strong SKI reduction | [8 pages](paper/strong-reduction.pdf) | [strong-reduction.tex](paper/strong-reduction.tex) | [Proof and example](PROOF.md) |
| How much eta is enough? | [4 pages](paper/fresh-variables.pdf) | [fresh-variables.tex](paper/fresh-variables.tex) | [Fresh-variable criterion](CRITERION.md) |

Build both papers with `python3 scripts/build_papers.py` using Tectonic 0.17.0. See the [build and update checklist](paper/README.md), [shared LaTeX style](paper/tlca.sty) and [references](paper/references.tex).

[The TLCA list](https://tlca.di.unito.it/opltlca/opltlcasu8.html) credits David and Minari with independent solutions. The confluence theorem is established mathematics. This project checks it in Lean, proves a mixed-bracket extension and gives a fresh-variable criterion for related reductions. No priority claim is made.

For example, S K I a contracts to K a (I a) and then to a. Strong reduction also permits the step S K I → I under abstraction. Applying it first yields I a and then a. To reproduce the full verification, run `python3 scripts/check.py` with Lean 4.33.1.

## Extension. How much eta is enough?

Under ordinary SKI contractions and application contexts, a system with the same equations as strong reduction is confluent exactly when it can cancel a fresh argument from a join. If f x and g x can meet and x is fresh for both terms, f and g must also be able to meet.

[The four-part note](CRITERION.md) explains why the contextual auxiliary system fails that test and how to fix it. In the bracket rule, look for eta only once at the root. Even a variant that recognizes just **one chosen fresh name per term** can simulate every original strong step. This condition is sufficient. The exact criterion concerns joins.

| Result | Lean entry point |
|---|---|
| Equivalence for any sound reduction with the ordinary rules | [criterion and one_criterion](Strong/JoinCriterion.lean) |
| Same equations for every permitted bracket policy | [equations](Strong/BracketPolicy.lean) |
| Counterexample and root-only eta repair | [failed_test and outer_repair](Strong/BracketPolicy.lean) |
| Directed simulation with one fresh name per source | [simulate and one_name_confluence](Strong/OneName.lean) |
| Two terms that join despite disjoint successful names | [no_shared_name and different_names](Strong/OneName.lean) |

## Original results

| Claim | Lean entry point |
|---|---|
| Exact terms, bracket and reduction | [Strong.Step](Strong/Core.lean) |
| Equivalence with Hindley and Seldin's deductive presentation | [Strong.Textbook.exact_relation](Strong/Specification.lean) |
| Analytic proof by eliminating transitivity | [Strong.Minari.confluence](Strong/Minari.lean) |
| Repaired proof by parallel developments of marked SKI terms | [Strong.David.confluence](Strong/David.lean) |
| Repaired transfer inside David’s auxiliary system | [Strong.David.repaired_transfer](Strong/David/Auxiliary.lean) |
| Corrected subterm and erasure statements | [Strong.David.Labels](Strong/David/Repairs.lean) |
| Both proofs recognize exactly the same pairs | [Strong.agreement](Strong/Comparison.lean) |
| Paths with independent bracket choices have an original strong join | [Strong.mixed_join](Strong/Choices.lean) |
| Two orders of contracting S K I a | [Strong.Examples.worked](Strong/Examples.lean) |

The two confluence theorems have type `Confluent Step`. This expands to the statement that for every term t, if t reduces in zero or more steps to a and b, then a and b each reduce to the same d.

## Exact scope

David's [arXiv manuscript](https://arxiv.org/abs/0905.2545v1) and [HAL deposit](https://hal.science/hal-00384573v1/document) contain an auxiliary claim that fails under ordinary application contexts. For a variable y, the auxiliary term S (K I) (S (K y) I) reaches both y and S (K I) y. Each endpoint is auxiliary-normal. In the requested strong reduction the second endpoint still reduces to y.

Lean checks this failure of Theorem 13 and both failures in Lemma 44. It also checks counterexamples and weaker replacements for the label statements in Lemmas 24 and 38. The typeset article was unavailable, so the findings concern the inspected manuscripts. See the [counterexamples](notes/david-peak.md) and [sources and search limits](notes/sources.md).

David's Theorem 12 on equality of the generated equations does hold. The repair selects particular paths inside the auxiliary system. Expand the constants of two equivalent terms. The expansions have an auxiliary join. The original terms reach that very same result by strong reduction. This bypasses the original argument about fair terms and the beta-only Proposition 42.

The [Minari route](https://doi.org/10.1007/s00153-008-0109-z) proves transitivity elimination for the needed I, K, S system. It combines the treatment of head introduction, inversion and extensionality. Minari's broader result for arbitrary combinator systems lies outside this formalization.

## Reproduce the checks

Use Lean 4.33.1 and Lake from the [pinned toolchain](lean-toolchain). The [manifest](lake-manifest.json) has no external packages. With Python 3 and the toolchain installed, run this from the directory containing this file.

```sh
python3 scripts/check.py
```

The [checker](scripts/check.py) copies only sources and build metadata to a fresh directory under this project. It checks the toolchain commit, import graph, public statements, [proof dependencies](scripts/Dependencies.lean) and exact axiom sets. It then replays the full imported proof environment in an empty Lean kernel. The two routes share only the core definitions and elementary lemmas. Lean's own kernel performs replay. This is separate from the internal mathematical reviews.

For an ordinary local build and inspection, run

```sh
lake build Strong
lake env lean Check.lean
lake env leanchecker --fresh Strong
```

See [the exact axiom report](evidence/axioms.txt), [clean replay evidence](evidence/replay.txt) and [review record](REVIEW.md). The two main theorems depend only on Lean's propositional extensionality and quotient soundness. The counterexample to auxiliary confluence is axiom-free. This work has had internal AI review only.
