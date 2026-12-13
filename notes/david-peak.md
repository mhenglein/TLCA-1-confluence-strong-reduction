# A fork in David's auxiliary system

This check concerns [René David's preprint, arXiv:0905.2545v1](https://arxiv.org/pdf/0905.2545), Definitions 9 and 10, Theorem 13 and Lemma 44. It uses ordinary application contexts for Definition 10. The preprint omits a repeated context-closure clause there, but uses reductions in subterms, for example in Lemma 11 and in the proof of Lemma 47. The claim here is specific to that reading and version.

Write B for his bracket without the eta shortcut and let x and y be different variables. Application associates to the left. Take

    p = S (K I) (S (K y) I)
      = Bx (I (y x)).

Two reductions are available.

1. Lift I (y x) → y x under Bx. This gives S (K y) I. Rule 3 then yields y.
2. Apply rule 3 in the right argument. This gives S (K I) y.

Both endpoints are normal in the auxiliary system. A variable has no redex. The second term has too few arguments for a weak S contraction. Neither rule 2 nor rule 3 matches. Its right argument y prevents the whole term from being any B abstraction. Such abstractions are I, K t or S a b with both a and b themselves abstraction shapes. The proper subterms S, K, I, K I, S (K I) and y have no reductions either. In particular K I can be a B abstraction only of I.

Thus the contextual form of Theorem 13 fails. This also gives a mixed peak against the commutation in Lemma 44. The first step on the first path belongs to rules 1, 2 and 4. The first step on the second path belongs to the subsystem of Definition 43. From S (K y) I that subsystem has only the term itself and y as descendants. The other endpoint is already normal.

The exact problem uses the bracket [x] with the eta shortcut. Here the missing reduction is available. With x fresh,

    (S (K I) y) x → (K I x) (y x) → I (y x) → y x.

Lift these three steps under [x]. The endpoints become S (K I) y and y. This distinction is essential. The example does not refute the TLCA theorem.

The checked definitions are in [System.lean](../Strong/David/System.lean). The two paths, the normality proofs, the failure of auxiliary confluence and the positive strong join are in [Peak.lean](../Strong/David/Peak.lean).

## The missing square

[Commutation.lean](../Strong/David/Commutation.lean) defines Definition 43 separately as Eta43. It checks the two one-step arms and proves that no square exists even with zero or more steps on the other sides. In particular, the proof of `Peak.not_commute` does not assume the beta subsystem confluent. Nor does the proof of `Peak.not_confluent` use this commutation result.

The same fork also refutes the confluence part of Lemma 44. The first arm uses only I lifted under B and then shrink. The second uses shrink inside the application. All are Definition 43 steps. Every such step is allowed by Definition 10, so the two normality proofs still apply. See [eta43_not_confluent](../Strong/David/Repairs.lean).

The relevant passages agree in the [HAL deposit](https://hal.science/hal-00384573v1/document), with a one-page offset from the manuscript numbering. The publisher's typeset article was unavailable for inspection. The version limits matter, as does the contextual reading of Definitions 10 and 43.

## Two earlier tests on the labels

[Labels.lean](../Strong/David/Labels.lean) defines the labelled syntax, the set-valued brackets of Definition 15, the steps of Definition 16, subterms and erasure. Its two flags for S encode indices 0 through 3. K and I each have one flag.

**Lemma 24.** Choose different variables a and b. The term K₀ K₀ is an allowed constant abstraction of K₀ over a. It also occurs as the right child of S₂ (K₀ a) (K₀ K₀), an allowed abstraction of a K₀ over b. But K₀ K₀ is no subterm of a K₀, and the two variables are different. This tests the statement with the ordinary address-based subterm relation of Definition 18. See `Labels.not_lemma24`.

**Lemma 38.** Choose three distinct variables a, b and x. The inner step I₁ a b → a b lifts under a label-0 bracket over x. Both bodies are constant in x. Choose the constant encoding at the source and the split encoding at the target, as allowed by Definition 16(1d).

    K₀ (I₁ a b)  →  S₂ (K₀ a) (K₀ b)

For Lemma 38 the Lean encoding quantifies over the labelled source directly. Every labelled term is a labelling of its own erasure, so the claimed implication would have to hold in this instance. After removing the labels, K (I a b) cannot reach S (K a) (K b) by *any* finite sequence of Definition 10 rules 1, 2 and 4. Every reduct of K t still has outer form K u. In the bracket case, Bx v = K t forces v = t with x fresh for t. A body step preserves that freshness, so the new bracket still starts with K. The remark following Definition 16 already describes the issue. See `Labels.no_erased_path` and `Labels.not_lemma38`.

## What survives after two changes

Both replacements below are proved in [Repairs.lean](../Strong/David/Repairs.lean). Neither needs confluence.

**Allow renaming in Lemma 24.** Suppose t is a labelled bracket of u over y, with index i. Let w be a labelled bracket of v over x, with index j. If t occurs in w, then either t occurs in v or i = j and u with y replaced by x occurs in v.

First consider equal bracket outputs. Matching I recovers the two hole variables. Matching K recovers the very same constant, in which the old variable is absent. Matching two S patterns reduces the problem to the children. In all three cases the outer labels agree. Thus changing the name in the first body recovers the second body exactly. For the subterm assertion, induct on the construction of w. The root case uses the equality result. A subterm inside a constant payload already occurs in v. In the split case descend into the relevant child. No complete bracket can be just the K or S head, or the partial S application.

**Allow constant pairs to collapse in Lemma 38.** Call S (K a) (K b) → K (a b) a fold. Permit folds under application and B. Write β for the contextual subsystem of Definition 10 using rules 1, 2 and 4. For every single labelled step from p to q, there are u and v with

    erase(p)  →fold*  u  →β  v  ←fold*  erase(q).

Induct on how a labelled bracket was built. Its erasure folds to the unique B bracket of the erased body. A split first folds its two children. If both are constant in the variable, one more fold gives the K case. Otherwise the S case is already in place. Now induct on the labelled step. A basic contraction needs no folds. Application transports the two paths in context. At a bracket, first fold each erased bracket to B and then lift both inner fold paths and the one inner β step.

In the counterexample above, the left erasure needs no folds. Contract I under K to obtain K (a b). The right erasure reaches the same term by one fold. Since every fold is a β step, this gives a β join for each erased step. Composing these joins along a labelled path would need further proof.

The replacements do not settle termination of fair developments or confluence of the beta-only subsystem. The separate repair in [the main proof](../paper/strong-reduction.pdf) avoids these claims and Lemmas 46 and 47.
