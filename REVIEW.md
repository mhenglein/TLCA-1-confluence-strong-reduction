# Verification and review

Codex prepared the proof reconstruction, Lean sources, counterexamples, extension and verification scripts. Three separate AI reviewers checked the work internally. There has been no external peer review or submission.

## 14 December 2026 revision

### One fork for both counts

Consider the [allowed policies](Strong/BracketPolicy.lean#L98) with merge, shrink and both application contexts. A [hit](Strong/ThreeTests.lean#L11) is a literal return at the root of a fresh application. Write `P = S (K (K v))` and take distinct fresh names `p,q`. The three ordinary contractions `P p q →* v` give a [fork inside the chosen policy](Strong/Minimum.lean#L251) from `A_p(A_q(P p q))`.

1. Optimize the inner bracket under the outer one, then optimize the outer one. The result is `P`.
2. First lift the contractions under both brackets. The same two optimizations now give `K (K v)`.

The previous lower bound passed through a strong path and equality of conversions. Now the two arms use only the policy rules. For a tree of variables `v`, the existing first-change argument forces either a chain at S or K or a hit on one of `K v`, `K (K v)`, `P`. Take the tree of names 0 through n in order. Each of the three candidates weighs more than n and any fresh name for it exceeds n. Increase n to the maximum of the last weight and name. Three rounds, or a chain at any round, give [one triple](Strong/Minimum.lean#L334) with strictly increasing weights and distinct names. The chain's names need not increase. The [weight argument](Strong/Orbits.lean#L154) even excludes covering all hits by arbitrary relabellings of two source terms.

On the upper side, [application of any permitted bracket](Strong/OneName.lean#L19) implements substitution at any argument. This single induction gives both reapplication to a variable and the two openings of the S mark in the [symmetric construction](Strong/Opening.lean). The construction still needs a directed path from every plain bracket to its chosen output and a path expanding S. Its confluence corollary uses the development proof.

### Which patterns are forced?

The [classification](Strong/Rigidity.lean#L241) adds a conclusion to the numerical bound. A [three-pattern cover](Strong/Rigidity.lean#L167) maps both coordinates of each representative by the same permutation. Its weights are bounded, so a chain is forced. The three different weights occupy the three orbits. To rule out K as the head we need a separate argument.

[Type preservation](Strong/Rigidity.lean#L74) uses Boolean streams with interleaving as the arrow constructor. Even and odd positions give its two-sided inverse. Thus every type decomposes as an arrow, including the type of a fresh eta return. A permitted output has type `α → β` exactly when the body has type `β` with the tested name assigned `α`. A split uses the same intermediate type in the two child derivations. These assignments are an invariant of paths in the untyped system. Typability is never a premise on the policy.

With F the all-false stream and T the all-true stream, `K (K y)` has type `F → T → F` when y, the variable of index zero, has type F. No `S p` can have it, since that would require `F = T → δ` and the first bits disagree. In any join of the [fork](Strong/Minimum.lean#L251) for v = y, the arm starting at `S (K (K y))` must therefore take a first step out of the form `S p`. This [forces a hit](Strong/Rigidity.lean#L156) at S or some `S p`, ruling out a cover occupied by a K chain.

With a three-pattern cover, even without symmetry, there is [an S chain](Strong/Rigidity.lean#L218) and [all hits have one of its three shapes](Strong/Rigidity.lean#L231). Symmetry fills the three orbits, so the set of successful pairs is exactly that of `uniform`. Equality of full policies and a converse giving confluence from that set alone are outside this result. The earlier separation in [SameTests.lean](Strong/SameTests.lean) uses fixed names.

### Audit of the marked transfer

In [David's arXiv v1, pp. 4 and 13](https://arxiv.org/pdf/0905.2545#page=13), Definitions 9, 10 and 43 explain the distinction between the brackets and the two subsystems. The manuscript uses application contexts in Lemmas 11 and 47. Under this reading the [normal fork](Strong/David/Peak.lean#L94) defeats auxiliary confluence, and the [mixed peak](Strong/David/Commutation.lean#L94) defeats the commutation in Lemma 44. These tests leave Proposition 42 open here. The HAL comparison is from the [previous source check](notes/sources.md). The typeset text remains unverified.

The [repaired transfer](Strong/David/Auxiliary.lean#L130) takes an auxiliary zigzag to a strong zigzag. The development diamond joins the two marked codes. Projection and unique readback give strong paths from the original ends to the same term d. Each development follows auxiliary steps, and a final shrink path from the common code to d completes both auxiliary paths. They start at the marked ends. The [dependency tests](scripts/Dependencies.lean) now check the transfer itself, the two mixed diamond cases, the commutation counterexample and their separation from both final confluence theorems.

[One marked endpoint can fail](Strong/David/Auxiliary.lean#L175) even when the side is chosen after seeing the fork. Put two copies of the old source under a fresh variable head and reduce to `h y o` and `h o y`, with `o = S (K I) y`. Auxiliary paths act separately on the arguments. Marking the left endpoint leaves y against o in the first position, and marking the right leaves o against y in the second. The two normal forms differ. This axiom-free test concerns the specific map `David.mark`.

### Comparison with main at 521456a

The [same traversal](scripts/Dependencies.lean#L7) follows references in elaborated declaration values, including private and generated project constants. It counts each reachable declaration once and excludes the root. These numbers measure proof dependencies, not file size, running time or references appearing only in types.

| Root | [Base](https://github.com/mhenglein/TLCA-1-confluence-strong-reduction/commit/521456af474eee452bd68568befaae2b40694331) | [Revised replay](evidence/replay.txt) |
|---|---:|---:|
| `minimum_three` | 175 | 147 |
| `minimum_mass` | 168 | 142 |
| `minimum_orbits` | 179 | 154 |
| `uniform_orbits` | 89 | 93 |
| `uniform_confluence` | 330 | 323 |
| `David.repaired_transfer` | 270 | 270 |

The orbit enumeration shares extra transport lemmas with the classification. The library grows overall with the classification, the test of one-sided marking and the retained earlier statements. The numerical proof excludes the typing argument, `Step`, `Converts`, the full equations theorem, the upper constructions and both original confluence proofs.

To replay the base counts from a clone containing the history, run these commands at the repository root. The main checker prints the revised counts.

```sh
export LEAN_NUM_THREADS=1
mkdir -p tmp
base=$(mktemp -d tmp/counts.XXXXXX)
git archive 521456af474eee452bd68568befaae2b40694331 Strong.lean Strong lean-toolchain lakefile.toml lake-manifest.json | tar -x -C "$base"
sed '/^def checkRoute/,$d' scripts/Dependencies.lean > "$base/Count.lean"
sed -n '/^-- Count reachable/,$p' scripts/Dependencies.lean >> "$base/Count.lean"
(cd "$base" && lake build Strong && lake env lean Count.lean)
```

Three independent internal AI readings checked the shared witnesses, substitutions and transport, the stream typing and orbit argument, and the two-endpoint counterexample. The reads were separate from the kernel replay. Searches for strong reduction with bracket design, eta, typing, permutation and renaming turned up [general bracket design](https://doi.org/10.1016/j.entcs.2020.02.011) and [Curry-style type assignment, §3.1](https://plato.stanford.edu/entries/logic-combinatory/). I found no matching classification in the results examined. The [earlier search limitations](notes/sources.md) still apply.

**Open question.** For an allowed symmetric policy with exactly these three success patterns and a path from each plain output to the chosen output, does confluence force a path from S to its mark? [FromPlain.confluence](Strong/Opening.lean#L92) proves the sufficient direction. The classification alone says nothing about the chosen output on `a c (b c)`. That output is the first target bracket in the construction of the expansion.

## Independent checks on 13 December 2026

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
- The independent lower-bound review checked the argument in [Minimum.lean](Strong/Minimum.lean) against the allowed choices. A two-argument S obstruction can be exposed by a split even without a root success. The proof instead uses S (K (K v)) with only one argument on S. It permits arbitrary choices below each split. The conclusion requires three distinct terms and names. It leaves the specific indices free.
- [The control policy](Strong/SameTests.lean) has exactly the same outputs on all f x inputs. It changes one output elsewhere. Its paths are exactly David’s contextual plain paths, so it fails confluence. The negative proof uses the original counterexample and neither strong confluence theorem.

The first 83 axiom reports match the one-name revision byte for byte. The public checks expand the lower-bound statement and spell out its quantifiers. The dependency check separates the lower proof from the upper construction, the two original confluence theorems and the fresh-argument criterion.

## Review of variable symmetry

Two internal reviewers separately checked the sufficient condition and the pattern bound.

- [The shared induction](Strong/Expansion.lean) preserves the form of a strong step. In the three cases for S it can work with either the expanded plain system or the actual paths of a chosen policy. [The second argument](Strong/Opening.lean) requires an allowed policy, a path from S to its mark, and a path from every plain output to the chosen one. These assumptions are directed. Neither a reverse path nor a general rule cancelling fresh arguments is assumed.
- [The uniform policy](Strong/Pattern.lean) has no globally plain index. It commutes with every injective renaming. Each exceptional output is one shrink from its plain result. The same proof works for the previous literal table. The simulations use neither confluence theorem. Both conclusions on confluence use the development proof for the original relation.
- [The orbit proof](Strong/Orbits.lean) treats two successful pairs as one pattern exactly when a bijection of variable names carries one to the other. The three representatives have weights 1, 3 and 5. The theorem `minimum_mass` proves that any allowed confluent policy has three successful terms with strictly increasing weights. Arbitrary variable relabelling preserves weight. Therefore two representatives cannot cover every success, even without assuming symmetry. This weight argument alone leaves the shapes undetermined. The 14 December classification above adds a separate invariant.
- Permutation invariance implies that a term with one successful name accepts every fresh name. Since confluence requires successes, at least one fixed term accepts arbitrarily large indices. The example still rejects every name for K. The literal three-entry policy is outside this symmetric class.

The first 120 axiom reports match [the earlier three-input result](https://github.com/mhenglein/TLCA-1-confluence-strong-reduction/commit/bbf23b95c9528a78f71274e98a5877d74798ab88) byte for byte. An initial case split in the new pattern bound introduced classical choice. The final proof decides equality of natural weights explicitly.

## Lean proof index

### Original question and mixed brackets

| Claim | Lean entry point |
|---|---|
| Exact terms, bracket and reduction | [Strong.Step](Strong/Core.lean#L39) |
| Equivalence with Hindley and Seldin's deductive presentation | [Strong.Textbook.exact_relation](Strong/Specification.lean) |
| Analytic proof by eliminating transitivity | [Strong.Minari.confluence](Strong/Minari.lean#L100) |
| Repaired proof by parallel developments of marked SKI terms | [Strong.David.confluence](Strong/David.lean#L44) |
| Repaired transfer inside David’s auxiliary system | [Strong.David.repaired_transfer](Strong/David/Auxiliary.lean#L130) |
| Neither choice of a single marked endpoint suffices | [Peak.both_marks_needed](Strong/David/Auxiliary.lean#L175) |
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
| A common triple with separated weights and names | [minimum_separated](Strong/Minimum.lean#L334) |
| Every symmetric three-pattern optimum has the same hits | [optimal_hits](Strong/Rigidity.lean#L241) |

## Checks on the 14 December articles

[Issue 1](https://github.com/mhenglein/TLCA-1-confluence-strong-reduction/issues/1) records the scope and handoff. Separate internal AI readers compared the revisions with the [previous articles](https://github.com/mhenglein/TLCA-1-confluence-strong-reduction/tree/521456af474eee452bd68568befaae2b40694331/paper) and the formal statements. The resulting clarifications include the choice of index zero in the type obstruction, the freshness needed for substitution, and the scope of the counterexample to marking a single endpoint.

Both articles pin the local proof commit `91d735ba1626f3faf383c27c861f5a9444f358bd`. All 28 declaration links in the [main paper](paper/strong-reduction.pdf) and 48 in the [companion](paper/fresh-variables.pdf) were checked against that Git object, including line numbers. The PDF links require the commit to be available on GitHub for online use. The [proof index](#lean-proof-index) works from this checkout.

All 24 pages were rendered and inspected. The fonts are embedded and all 124 internal PDF links resolve. Tectonic 0.17.0 passed the [clean build checks](paper/README.md). The seven files extracted from the [source ZIP](paper/tlca-1-sources.zip) matched the staged inputs. An independent build from those files reproduced both PDFs and the ZIP byte for byte. The [download on main](https://raw.githubusercontent.com/mhenglein/TLCA-1-confluence-strong-reduction/refs/heads/main/paper/tlca-1-sources.zip) follows the published version.

## Review of the 13 December articles

Two internal AI readers compared the new LaTeX with [the previous papers](https://github.com/mhenglein/TLCA-1-confluence-strong-reduction/tree/f58809474d39b99aaa951c35af352e66f206f8e7/paper) and the corresponding Lean proofs. They read the mathematics before checking the code. The revision changes presentation and keeps the Lean library, proof dependencies and axiom records unchanged.

- The main paper now makes explicit that the bound on simulated steps uses the fixed union of flexible and contextual auxiliary reduction. The first reader checked this against [the proof of the mixed result](Strong/Choices.lean), the six head prefixes, strict decrease in the two mixed diamond cases and the [labelled rules](Strong/David/Labels.lean).
- The companion distinguishes literal inputs from patterns under renaming. The second reader checked the three paths for partial applications of S, [the path induction](Strong/Expansion.lean), the hypotheses on the [chain of successful inputs](Strong/Minimum.lean) and the [lower bound by weight](Strong/Orbits.lean). Both readers rechecked the clarifications.

The [publication rules](AGENTS.md) and [build guide](paper/README.md) govern future updates. The two 13 December articles had 11 pages each. All 22 pages were rendered and inspected. The PDFs retain the earlier links and add 65 links to individual Lean declarations at the two pinned revisions. Building from the [standalone sources](paper/tlca-1-sources.zip) reproduces both PDFs and the archive byte for byte.

## Reproducibility

The 13 December main paper linked to its [verified Lean revision](https://github.com/mhenglein/TLCA-1-confluence-strong-reduction/tree/692a63b37a581ee507c771eb95e8ef7628b61ad8). The 13 December companion linked to the [verified symmetry proof](https://github.com/mhenglein/TLCA-1-confluence-strong-reduction/tree/a0cb041dd4a69ad0f1029382244cf9f03bf2e342). The two LaTeX sources now carry the complete arguments and examples. The former Markdown paper URLs point readers to the PDFs and sources. The publication at [bbf23b9](https://github.com/mhenglein/TLCA-1-confluence-strong-reduction/commit/bbf23b95c9528a78f71274e98a5877d74798ab88) preserved both paths and the original paper URL. The two earlier local working branches were retired after verifying their tips on public main. [The publication history](https://github.com/mhenglein/TLCA-1-confluence-strong-reduction/commits/main/paper/) records each revision on main.

[The clean run](evidence/replay.txt) checks 35 library modules and [181 exact axiom sets](evidence/axioms.txt). The source digest covers the Lean library, Check.lean, the dependency check, the Lake project and manifest, and the toolchain pin. The build uses no third-party dependency and no existing project object files. Both routes import only Strong.Core and Strong.Basic in common. The root module imports every proof module, including the negative tests and the textbook comparison.

The two confluence proofs depend on `propext` and `Quot.sound`. They use no choice axiom. The early proof used a generic equality simplifier that pulled in a classical order instance. Specializing the computation on natural numbers removed that dependency. The counterexamples to Theorem 13, Lemma 24 and confluence in Lemma 44 are axiom-free. [Check.lean](Check.lean) restates the main signatures, and [the verifier](scripts/check.py) rejects a changed axiom list, an omitted module or a change in the staged inputs during replay.

[An additional check](scripts/Dependencies.lean) reads the elaborated proof terms. It follows references to project declarations and tests named dependencies for 34 results. For example, the auxiliary transfer uses the development diamond and Theorem 12. It does not use either final confluence theorem. The criterion and outermost repair use Minari’s elimination and neither final confluence theorem. The simulation uses the canonical substitution lemma, with neither confluence theorem nor transitivity elimination. The last confluence result for designated names uses `David.confluence`. The check runs separately from the proof library.

The first 56 axiom results agree with the original checkpoint. The next 27 cover the criterion and one-name proof. The next 37 cover expansion, optimality and separation. The next 38 check the shared proof and the symmetry results. All 158 match the 13 December reports byte for byte. The final 23 cover the new counterexample, shared lemmas and classification. All are axiom-free or use only `propext` or `propext` together with `Quot.sound`. The explicit failed fresh test is axiom-free.

The fresh replay uses Lean's own `leanchecker --fresh Strong`. It starts with an empty environment and replays the imported constants. It does not provide an independent kernel implementation or verify that the informal source was transcribed correctly. Source comparison and mathematical review address that separate question.

## Scope left open

The original confluence theorem and the three-pattern minimum have no remaining Lean premises. The repair bypasses the fair-development normalization argument, the beta-only Proposition 42 and the original transfer via Lemmas 46 and 47. Those subsidiary claims have no positive proof in this project. See [the separate research note](notes/strategy.md). The proof of Minari's cut theorem covers the required SKI system. The full class of primitive combinator families is outside this check.
