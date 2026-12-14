# TLCA 1 · Confluence of strong reduction

**Can two finite strong reductions of the same SKI term always meet again? Yes.** [Curry and Hindley’s problem](https://tlca.di.unito.it/opltlca/opltlcasu8.html) asks for a direct proof. Lean checks two independent proofs for [βη-strong reduction](Strong/Core.lean#L39) on open, untyped terms, with no termination assumption or appeal to lambda-calculus confluence.

[Pierluigi Minari’s proof](Strong/Minari.lean#L100) eliminates transitivity. [The reconstruction of René David’s proof](Strong/David.lean#L44) uses parallel developments. Under both application contexts, the auxiliary relation in David’s arXiv and HAL manuscripts has an [unjoinable fork](notes/david-peak.md). The [repair](Strong/David/Auxiliary.lean#L130) gives one common reduct, reached by auxiliary paths from both marked endpoints and strong paths from the originals. [One fork defeats both choices of a single mark](Strong/David/Auxiliary.lean#L175). The typeset article was unavailable. The [beta-only question](notes/strategy.md) remains open here.

[Main paper](paper/strong-reduction.pdf) · [LaTeX](paper/strong-reduction.tex) · [Companion](paper/fresh-variables.pdf) · [LaTeX](paper/fresh-variables.tex) · [Source ZIP](paper/tlca-1-sources.zip) · [Proof index](REVIEW.md#lean-proof-index)

## How much eta is enough?

Fix a [bracket algorithm](Strong/BracketPolicy.lean#L98) choosing an applicable I, K or eta clause, or splitting an application with [independently permitted children](Strong/Choices.lean#L15). [Reduction](Strong/BracketPolicy.lean#L24) includes SKI, merge, shrink, both application contexts and lifting through that algorithm. Count a [success](Strong/ThreeTests.lean#L11) for `(f,x)` where `x` is absent from `f` and abstracting `x` from `f x` returns exactly `f`.

| Variable names | Minimum for confluence | Construction |
|---|---|---|
| May distinguish names | [Three pairs](Strong/Minimum.lean#L344) | [Fix indices 0, 1, 2](Strong/ThreeTests.lean#L108) |
| [Respect permutations](Strong/Orbits.lean#L37) | [Three patterns](Strong/Orbits.lean#L154), [infinitely many pairs](Strong/Orbits.lean#L123) | [Use all distinct names](Strong/Pattern.lean#L64) |

Two pairs share a pattern when a single permutation renames both coordinates together. For every symmetric optimum, [the successful pairs are exactly](Strong/Rigidity.lean#L241) the following, with `a, b, c` pairwise distinct.

```text
(S, a)     (S a, b)     (S a b, c)
```

Drop the final variable on these calls, using [fixed names](Strong/ThreeTests.lean#L118) or [all their permutations](Strong/Orbits.lean#L90). Use the plain bracket elsewhere. The classification leaves other outputs unspecified.

For a confluent policy, [a family of forks on variable trees](Strong/Minimum.lean#L251) forces [three successes](Strong/Minimum.lean#L334) with distinct names and strictly increasing term weights. Renaming preserves weight. The pattern lower bound now depends on [154 project declarations, down from 179](REVIEW.md#comparison-with-main-at-521456a).

## Reproduce the checks

Use Python 3, [Lean 4.33.1](lean-toolchain) with Lake and no external packages, and [Tectonic 0.17.0](paper/README.md) for the papers.

```sh
LEAN_NUM_THREADS=1 python3 scripts/check.py
python3 scripts/build_papers.py --check
```

The [clean run](evidence/replay.txt) checks 35 modules, [181 exact axiom sets](evidence/axioms.txt) and [dependencies of 34 results](scripts/Dependencies.lean), then replays the proofs in a fresh kernel environment. Both confluence proofs use only `propext` and `Quot.sound`. PDF declaration links target local commit `91d735b` and require it on GitHub. [Internal AI review only](REVIEW.md). No priority claim.
