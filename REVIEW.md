# Verification and review

13 December 2026. Codex prepared the proof reconstruction, Lean sources, counterexamples, extension and verification scripts. Three separate AI reviewers checked the work internally. There has been no external peer review or submission.

## Independent checks

- One reviewer checked David's argument against the arXiv and HAL deposits. They checked the fork independently, then followed the repaired proof through shape separation, unique readback, parallel substitution, the diamond, projection and transfer. They confirmed that the repaired theorem does not use the disputed claims.
- A second reviewer inspected both routes with particular attention to Minari's proof. They checked fresh-variable substitution, head inversion, the multiple-hole factorization, removal of transitivity and extraction. They also reviewed the mixed extension, the comparison and the proof text. They found no soundness gap in the checked endpoints.
- A third reviewer compared the proof text, the complete textbook rule list and both directions of the correspondence in [Specification.lean](Strong/Specification.lean). They confirmed the treatment of reflexivity and the scope of the repaired proof. They also checked that every development gives a Definition 10 path and that [the auxiliary transfer](Strong/David/Auxiliary.lean) uses expansions on both endpoints.

The second reviewer also checked the [label repairs](Strong/David/Repairs.lean) and the separate counterexample to confluence of Definition 43. The two replacements are local results. They do not establish Proposition 42.

The reviews identified distinctions made explicit in [the proof](paper/strong-reduction.pdf) and [the counterexample note](notes/david-peak.md).

1. The development proof uses a different marked relation. It does not validate the original fair-term argument.
2. The count-indexed analytic system compresses reflexivity on composite terms. The full rule system uses only atomic reflexivity. `WithCut.refl` constructs the general case by application. `eliminate` handles a cut below any rule.
3. The erasure test quantifies over a labelled source and its erasure. This supplies an instance of David's labelling claim.
4. The mixed-bracket theorem uses `David.confluence`. Single-step joinability is established independently.
5. A HAL author deposit is not evidence that the typeset version has identical wording.

## Review of the fresh-variable criterion

A separate reading of [the note](paper/fresh-variables.pdf) and the first three Lean modules checked the quantifiers and the direction of the paths. There are two different uses of freshness.

- `OneFresh` chooses a name per pair for a logical implication. In Minari’s cancellation case, we instantiate the proof with that name. We do not assume the tested reduction respects variable renaming. Under the stated hypotheses this condition is equivalent to testing every fresh name.
- `OneName` chooses a name per term that makes an actual bracket contraction an identity. The review checked what happens when the source and target use different names. The proof chooses the name for the substituted source. The target stays fresh, and merge and shrink take its bracket to the canonical result. The [worked example](Strong/OneName.lean) checks two terms that join despite disjoint successful names.

Review also clarified that `WithBracket David.block` recovers exactly the contextual Definition 10 relation. `WithBracket outer` replaces the bracket in its lifting rule. The simulation theorem is independent of confluence. Its application to the designated-name system uses the repaired development route.

## Review of the exact minimum

[The argument](paper/fresh-variables.pdf) concerns [allowed fixed policies](Strong/BracketPolicy.lean). It counts successful pairs (f, x) with x absent from f and A x (f x) literally equal to f. In particular it distinguishes a root return from eta choices used within a split.

- An independent reviewer checked the upper bound by [expansion of S](Strong/Expansion.lean). The induction records how each step acts. An arbitrary path on f x cannot simply be cancelled. The three exceptional calls produce the expansion by nesting three lifts of one S contraction. The reverse path gives a cycle. The simulation uses neither confluence theorem, while confluence of the new relation uses the verified development proof.
- A suggested stronger lower bound relied on S (K I) staying fixed when no bracket directly returns it. Its left child S can change. [The checked counterexample](Strong/ThreeTests.lean) gives a path to I without any successful name for S (K I).
- The independent lower-bound review checked the argument in [Minimum.lean](Strong/Minimum.lean) against the allowed choices. A two-argument S obstruction can be exposed by a split even without a root success. The proof instead uses S (K (K v)) with only one argument on S. It permits arbitrary choices below each split. The conclusion requires three distinct terms and names. It does not prescribe the three specific pairs of the upper construction.
- [The control policy](Strong/SameTests.lean) has exactly the same outputs on all f x inputs. It changes one output elsewhere. Its paths are exactly David’s contextual plain paths, so it fails confluence. The negative proof uses the original counterexample and neither strong confluence theorem.

The first 83 axiom reports match the one-name revision byte for byte. The public checks expand the lower-bound statement and spell out its quantifiers. The dependency check separates the lower proof from the upper construction, the two original confluence theorems and the fresh-argument criterion.

## Review of variable symmetry

Two internal reviewers separately checked the sufficient condition and the pattern bound.

- [The shared induction](Strong/Expansion.lean) preserves the form of a strong step. In the three cases for S it can work with either the expanded plain system or the actual paths of a chosen policy. [The second argument](Strong/Opening.lean) requires an allowed policy, a path from S to its mark, and a path from every plain output to the chosen one. These assumptions are directed. Neither a reverse path nor a general rule cancelling fresh arguments is assumed.
- [The uniform policy](Strong/Pattern.lean) has no globally plain index. It commutes with every injective renaming. Each exceptional output is one shrink from its plain result. The same proof works for the previous literal table. The simulations use neither confluence theorem. Both conclusions on confluence use the development proof for the original relation.
- [The orbit proof](Strong/Orbits.lean) treats two successful pairs as one pattern exactly when a bijection of variable names carries one to the other. The three representatives have weights 1, 3 and 5. The theorem `minimum_mass` proves that any allowed confluent policy has three successful terms with strictly increasing weights. Arbitrary variable relabelling preserves weight. Therefore two representatives cannot cover every success, even without assuming symmetry. The proof forces no particular choice of three shapes.
- Permutation invariance implies that a term with one successful name accepts every fresh name. Since confluence requires successes, at least one fixed term accepts arbitrarily large indices. The example still rejects every name for K. The literal three-entry policy is outside this symmetric class.

The first 120 axiom reports match [the earlier three-input result](https://github.com/mhenglein/TLCA-1-confluence-strong-reduction/commit/bbf23b95c9528a78f71274e98a5877d74798ab88) byte for byte. An initial case split in the new pattern bound introduced classical choice. The final proof decides equality of natural weights explicitly.

## Lean proof index

### Original question and mixed brackets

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

### Fixed bracket policies

| Result | Lean entry point |
|---|---|
| Equivalence for any sound reduction with the ordinary rules | [criterion and one_criterion](Strong/JoinCriterion.lean) |
| Same equations for every permitted bracket policy | [equations](Strong/BracketPolicy.lean) |
| Counterexample and root-only eta repair | [failed_test and outer_repair](Strong/BracketPolicy.lean) |
| Directed simulation with one fresh name per source | [simulate and one_name_confluence](Strong/OneName.lean) |
| Two terms that join despite disjoint successful names | [no_shared_name and different_names](Strong/OneName.lean) |
| Simulating strong steps by expanding S | [expand_simulation](Strong/Expansion.lean) |
| A confluent policy with just three successful pairs | [three_exact and three_confluence](Strong/ThreeTests.lean) |
| Lower bound for every allowed confluent policy | [minimum_three and bounded_chain](Strong/Minimum.lean) |
| Identical answers on every f x with different confluence | [tests_do_not_determine_confluence](Strong/SameTests.lean) |
| Simulation when plain outputs reach chosen outputs | [FromPlain.simulate and FromPlain.confluence](Strong/Opening.lean) |
| A symmetric example with no globally plain index | [uniform_exact, uniform_relabel and uniform_confluence](Strong/Pattern.lean) |
| A common proof for the literal table | [three_via_opening](Strong/Pattern.lean) |
| Every fresh name or none, and infinitely many literal successes | [all_fresh and infinitely_many_names](Strong/Orbits.lean) |
| Exact patterns up to permutation, with a lower bound by weight | [uniform_orbits, minimum_mass and minimum_orbits](Strong/Orbits.lean) |

## Review of the two articles

Two internal AI readers compared the new LaTeX with [the previous papers](https://github.com/mhenglein/TLCA-1-confluence-strong-reduction/tree/f58809474d39b99aaa951c35af352e66f206f8e7/paper) and the corresponding Lean proofs. They read the mathematics before checking the code. The revision changes presentation and keeps the Lean library, proof dependencies and axiom records unchanged.

- The main paper now makes explicit that the bound on simulated steps uses the fixed union of flexible and contextual auxiliary reduction. The first reader checked this against [the proof of the mixed result](Strong/Choices.lean), the six head prefixes, strict decrease in the two mixed diamond cases and the [labelled rules](Strong/David/Labels.lean).
- The companion distinguishes literal inputs from patterns under renaming. The second reader checked the three paths for partial applications of S, [the path induction](Strong/Expansion.lean), the hypotheses on the [chain of successful inputs](Strong/Minimum.lean) and the [lower bound by weight](Strong/Orbits.lean). Both readers rechecked the clarifications.

The [publication rules](AGENTS.md) and [build guide](paper/README.md) govern future updates. The two articles have 11 pages each. All 22 pages were rendered and inspected. The PDFs retain the earlier links and add 65 links to individual Lean declarations at the two pinned revisions. Building from the [standalone sources](paper/tlca-1-sources.zip) reproduces both PDFs and the archive byte for byte.

## Reproducibility

The main paper links to its [verified Lean revision](https://github.com/mhenglein/TLCA-1-confluence-strong-reduction/tree/692a63b37a581ee507c771eb95e8ef7628b61ad8). The companion links to the [verified symmetry proof](https://github.com/mhenglein/TLCA-1-confluence-strong-reduction/tree/a0cb041dd4a69ad0f1029382244cf9f03bf2e342). The two LaTeX sources now carry the complete arguments and examples. The former Markdown paper URLs point readers to the PDFs and sources. The publication at [bbf23b9](https://github.com/mhenglein/TLCA-1-confluence-strong-reduction/commit/bbf23b95c9528a78f71274e98a5877d74798ab88) preserved both paths and the original paper URL. The two earlier local working branches were retired after verifying their tips on public main. [The publication history](https://github.com/mhenglein/TLCA-1-confluence-strong-reduction/commits/main/paper/) records each revision on main.

[The clean run](evidence/replay.txt) checks 34 library modules and [158 exact axiom sets](evidence/axioms.txt). The source digest covers the Lean library, Check.lean, the dependency check, the Lake project and manifest, and the toolchain pin. The build uses no third-party dependency and no existing project object files. Both routes import only Strong.Core and Strong.Basic in common. The root module imports every proof module, including the negative tests and the textbook comparison.

The two confluence proofs depend on `propext` and `Quot.sound`. They use no choice axiom. The early proof used a generic equality simplifier that pulled in a classical order instance. Specializing the computation on natural numbers removed that dependency. The counterexamples to Theorem 13, Lemma 24 and confluence in Lemma 44 are axiom-free. [Check.lean](Check.lean) restates the main signatures, and [the verifier](scripts/check.py) rejects a changed axiom list, an omitted module or a change in the staged inputs during replay.

[An additional check](scripts/Dependencies.lean) reads the elaborated proof terms. It follows references to project declarations and tests named dependencies for 25 results. For example, the auxiliary transfer uses the development diamond and Theorem 12. It does not use either final confluence theorem. The criterion and outermost repair use Minari’s elimination and neither final confluence theorem. The simulation uses the canonical substitution lemma, with neither confluence theorem nor transitivity elimination. The last confluence result for designated names uses `David.confluence`. The check runs separately from the proof library.

The first 56 axiom results agree with the original checkpoint. The next 27 cover the criterion and one-name proof. The next 37 cover expansion, optimality and separation. The last 38 check the shared proof and the symmetry results. All are axiom-free or use only `propext` or `propext` together with `Quot.sound`. The explicit failed fresh test is axiom-free.

The fresh replay uses Lean's own `leanchecker --fresh Strong`. It starts with an empty environment and replays the imported constants. It does not provide an independent kernel implementation or verify that the informal source was transcribed correctly. Source comparison and mathematical review address that separate question.

## Scope left open

The original confluence theorem has no remaining Lean premise. The repair bypasses the fair-development normalization argument, the beta-only Proposition 42 and the original transfer via Lemmas 46 and 47. Those subsidiary claims have no positive proof in this project. See [the separate research note](notes/strategy.md). The proof of Minari's cut theorem covers the required SKI system. The full class of primitive combinator families is outside this check.
