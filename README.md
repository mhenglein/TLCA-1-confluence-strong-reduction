# TLCA 1 · Confluence of strong reduction

**Do two finite reductions of the same SKI term always lead to terms that can meet again? Yes.** [Curry and Hindley’s problem](https://tlca.di.unito.it/opltlca/opltlcasu8.html) asks for a direct proof for combinatory βη-strong reduction. The TLCA list credits René David and Pierluigi Minari with independent solutions.

[**Read the main paper (PDF)**](paper/strong-reduction.pdf) · [Editable LaTeX](paper/strong-reduction.tex) · [Exact rules](Strong/Core.lean) · [Lean proof index](REVIEW.md#lean-proof-index) · [Download both papers’ LaTeX sources (ZIP)](https://raw.githubusercontent.com/mhenglein/TLCA-1-confluence-strong-reduction/refs/heads/main/paper/tlca-1-sources.zip)

**What this project adds.** Lean verifies two proofs of the same theorem without assuming confluence of the lambda calculus. One [specializes Minari’s proof](Strong/Minari.lean). The other [repairs David’s development argument](Strong/David.lean). Both cover open terms without assuming termination.

**What remains.** The original question has no missing Lean step. A [counterexample](notes/david-peak.md) concerns David’s auxiliary system under application contexts in the arXiv and HAL manuscripts. The typeset article was unavailable. The repair bypasses the [separate beta-only question](notes/strategy.md), which remains unverified here. See [sources and search limits](notes/sources.md). Internal AI review only. No priority claim.

## How much eta is enough?

[**Read the companion paper (PDF)**](paper/fresh-variables.pdf) · [Editable LaTeX](paper/fresh-variables.tex) · [Shared proof](Strong/Opening.lean)

**One successful fresh name per term is unnecessary, even with symmetry.** For a fixed [allowed bracket](Strong/BracketPolicy.lean) with merge, shrink and both application contexts, count a success when abstracting a fresh variable `x` from `f x` returns exactly `f`.

| Rule for variable names | Exact minimum | Lean evidence |
|---|---|---|
| Can single out particular names | Three successful inputs in total | [Construction](Strong/ThreeTests.lean) and [lower bound](Strong/Minimum.lean) |
| Must respect permutations | Infinitely many inputs, exactly three patterns up to renaming | [Symmetric construction](Strong/Pattern.lean) and [pattern bound](Strong/Orbits.lean) |

Take distinct variables `a, b, c`. Drop the last variable from `S a`, `S a b` and `S a b c` when abstracting it. Use the plain bracket elsewhere. The first rule fixes indices 0, 1, 2. The second allows every choice of distinct names. Neither ever succeeds for `K`.

Lifting one contraction through those three calls expands `S`. This lets both systems simulate all strong steps. The first admits a cycle. Two allowed policies can [agree on every input of the form f x](Strong/SameTests.lean) yet differ on confluence. The [exact criterion](Strong/JoinCriterion.lean) concerns which terms can meet.

## Check the result

For a small [worked example](Strong/Examples.lean), `S K I a` reduces through either `K a (I a)` or `I a` to `a`. The second path lifts `K x x → x` under abstraction.

Use Python 3, [Lean 4.33.1](lean-toolchain) with Lake, and Tectonic 0.17.0 for the papers. The [Lean project](lake-manifest.json) has no external packages.

```sh
python3 scripts/check.py
python3 scripts/build_papers.py --check
```

The [clean replay](evidence/replay.txt) checks 34 modules, [158 exact axiom sets](evidence/axioms.txt) and [dependencies of 25 results](scripts/Dependencies.lean). Both confluence results use only propositional extensionality and quotient soundness. See the [review record](REVIEW.md).

To rebuild both PDFs and the source ZIP, run `python3 scripts/build_papers.py` in the repository or extracted package. See the [build guide](paper/README.md), [shared style](paper/tlca.sty), [verification note](paper/references.tex), [BibTeX database](paper/references.bib) and [publication rules](AGENTS.md).
