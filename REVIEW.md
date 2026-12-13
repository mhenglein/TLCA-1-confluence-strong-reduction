# Verification and review

13 December 2026. Codex prepared the proof reconstruction, Lean sources, counterexamples, extension and verification scripts. Three separate AI reviewers checked the work internally. There has been no external peer review or submission.

## Independent checks

- One reviewer checked David's argument against the arXiv and HAL deposits. They checked the fork independently, then followed the repaired proof through shape separation, unique readback, parallel substitution, the diamond, projection and transfer. They confirmed that the repaired theorem does not use the disputed claims.
- A second reviewer inspected both routes with particular attention to Minari's proof. They checked fresh-variable substitution, head inversion, the multiple-hole factorization, removal of transitivity and extraction. They also reviewed the mixed extension, the comparison and the proof text. They found no soundness gap in the checked endpoints.
- A third reviewer compared the proof text, the complete textbook rule list and both directions of the correspondence in [Specification.lean](Strong/Specification.lean). They confirmed the treatment of reflexivity and the scope of the repaired proof. They also checked that every development gives a Definition 10 path and that [the auxiliary transfer](Strong/David/Auxiliary.lean) uses expansions on both endpoints.

The second reviewer also checked the [label repairs](Strong/David/Repairs.lean) and the separate counterexample to confluence of Definition 43. The two replacements are local results. They do not establish Proposition 42.

The reviews identified distinctions made explicit in [the proof](PROOF.md) and [the counterexample note](notes/david-peak.md).

1. The development proof uses a different marked relation. It does not validate the original fair-term argument.
2. The count-indexed analytic system compresses reflexivity on composite terms. The full rule system uses only atomic reflexivity. `WithCut.refl` constructs the general case by application. `eliminate` handles a cut below any rule.
3. The erasure test quantifies over a labelled source and its erasure. This supplies an instance of David's labelling claim.
4. The mixed-bracket theorem uses `David.confluence`. Single-step joinability is established independently.
5. A HAL author deposit is not evidence that the typeset version has identical wording.

## Review of the fresh-variable criterion

A separate reading of [the note](CRITERION.md) and its three Lean modules checked the quantifiers and the direction of the paths. There are two different uses of freshness.

- `OneFresh` chooses a name per pair for a logical implication. In Minari’s cancellation case, we instantiate the proof with that name. We do not assume the tested reduction respects variable renaming. Under the stated hypotheses this condition is equivalent to testing every fresh name.
- `OneName` chooses a name per term that makes an actual bracket contraction an identity. The review checked what happens when the source and target use different names. The proof chooses the name for the substituted source. The target stays fresh, and merge and shrink take its bracket to the canonical result. The final example checks a pair of different terms that actually join despite disjoint successful names.

Review also clarified that `WithBracket David.block` recovers exactly the contextual Definition 10 relation. `WithBracket outer` replaces the bracket in its lifting rule. The simulation theorem is independent of confluence. Its application to the designated-name system uses the repaired development route.

## Reproducibility

[The clean run](evidence/replay.txt) checks 27 library modules and [83 exact axiom sets](evidence/axioms.txt). The source digest covers the Lean library, Check.lean, the dependency check, the Lake project and manifest, and the toolchain pin. The build uses no third-party dependency and no existing project object files. Both routes import only Strong.Core and Strong.Basic in common. The root module imports every proof module, including the negative tests and the textbook comparison.

The two confluence proofs depend on `propext` and `Quot.sound`. They use no choice axiom. The early proof used a generic equality simplifier that pulled in a classical order instance. Specializing the computation on natural numbers removed that dependency. The counterexamples to Theorem 13, Lemma 24 and confluence in Lemma 44 are axiom-free. [Check.lean](Check.lean) restates the main signatures, and [the verifier](scripts/check.py) rejects a changed axiom list, an omitted module or a change in the staged inputs during replay.

[An additional check](scripts/Dependencies.lean) reads the elaborated proof terms. It follows references to project declarations and tests named dependencies for twelve results. For example, the auxiliary transfer uses the development diamond and Theorem 12. It does not use either final confluence theorem. The criterion and outermost repair use Minari’s elimination and neither final confluence theorem. The simulation uses the canonical substitution lemma, with neither confluence theorem nor transitivity elimination. The last confluence result for designated names uses `David.confluence`. The check runs separately from the proof library.

The first 56 axiom results agree with the original checkpoint. The additional 27 include the new definitions, positive results and negative examples. All are axiom-free or use only `propext` or `propext` together with `Quot.sound`. The explicit failed fresh test is axiom-free.

The fresh replay uses Lean's own `leanchecker --fresh Strong`. It starts with an empty environment and replays the imported constants. It does not provide an independent kernel implementation or verify that the informal source was transcribed correctly. Source comparison and mathematical review address that separate question.

## Scope left open

The original confluence theorem has no remaining Lean premise. The repair bypasses the fair-development normalization argument, the beta-only Proposition 42 and the original transfer via Lemmas 46 and 47. Those subsidiary claims have no positive proof in this project. See [the separate research note](notes/strategy.md). The proof of Minari's cut theorem covers the required SKI system. The full class of primitive combinator families is outside this check.
