# How much eta is enough?

**One fresh name per term suffices.** In a variant of René David’s auxiliary reduction, the bracket A need only satisfy A x (f x) = f for one fresh variable x chosen separately for each f. Even two terms that join can have no successful name in common. The resulting system is confluent and can reproduce every original strong step by a directed path.

## 1. A fork that exposes the problem

Terms are variables numbered from zero, I, K, S and application. Application associates to the left. Write x # t when x does not occur in t. The ordinary steps are

    I a → a         K a b → a         S a b c → a c (b c).

The standard bracket [x]t returns K t when x # t, I when t is x, and f when t is f x with x # f. Otherwise t is a b and the result is S ([x]a) ([x]b). Strong reduction closes the ordinary steps under both sides of application and under this bracket. Write ≃ for its equations, obtained by finite zigzags of forward or reversed steps.

Let B be the same algorithm with the eta shortcut removed everywhere. In [David’s Definitions 9 and 10](https://arxiv.org/pdf/0905.2545#page=4), use B in the bracket rule and add

    S (K a) (K b) → K (a b)         S (K a) I → a.

These are called merge and shrink below. We take the rules in both application contexts as used in the manuscript. Let y be a variable and x # y. From P = S (K I) (S (K y) I) there are two paths.

    P → S (K y) I → y            P → S (K I) y.

Since P = B x (I (y x)), the left path lifts I (y x) → y x under B, then shrinks. The right path shrinks inside P. Both ends are normal. In particular, y is no B output, so S (K I) y cannot be a B output either. Its proper subterms are normal. Yet applying both ends to x gives a common result.

    S (K I) y x → K I x (y x) → I (y x) → y x.

The two ends agree when tested on x but cannot meet before application. This failure concerns the contextual auxiliary rules. The original [TLCA theorem](https://tlca.di.unito.it/opltlca/opltlcasu8.html) holds. See [the normality proofs](Strong/David/Peak.lean) and [the source qualifications](notes/david-peak.md).

## 2. When a fresh argument can be cancelled

Write a ↠ b for a finite path in a relation R, possibly empty. Write a ↓ b if there is a d with a ↠ d and b ↠ d. Confluence means that any two paths starting at the same term have endpoints that meet this way. Write a ≈ b for conversion by R, allowing steps in either direction.

**Theorem 1.** Suppose R can perform the three ordinary contractions by finite paths. Paths must be preserved by application on either side, and each R step must respect ≃. Then the following are equivalent.

1. R is confluent and its equations ≈ are exactly ≃.
2. For all f, g and all x fresh for both, f x ↓ g x implies f ↓ g.
3. For each f and g there exists an x fresh for both for which that implication holds.

If the equations are already known to agree, this characterizes confluence alone. In that case the criterion can be written as

    R confluent  ⇔  (f x ↓ g x  ⇒  f ↓ g)  for all fresh x.

The test still quantifies over all pairs of terms, so it gives no finite decision procedure. The third condition chooses a name for each pair. It asks about directed joins. An equation alone does not generally give a join.

**Proof.** Under condition 1, f x ↓ g x implies f x ≃ g x. Abstract x on both sides. Eta gives f ≃ g, hence f ≈ g. Confluence turns any such zigzag into a join by induction on the zigzag. This gives 2, and 2 implies 3 because there are infinitely many variables.

To prove that 3 implies 1, use [Minari’s transitivity elimination](https://doi.org/10.1007/s00153-008-0109-z) (Theorem 3.4.2) and adapt his Lemma 4.1. Every strong equation has a proof using reflexivity, application, reversing a head contraction on either side, and cancelling a fresh argument. A head contraction is an ordinary contraction possibly followed by extra arguments. For instance, S a b c d contracts to a c (b c) d. This is why the three ordinary rules plus closure under application suffice here.

Prove by induction that the two sides of any such proof meet under R after any simultaneous substitution σ. Reflexivity, application and the head cases use the path assumptions. In the cancellation case the premise compares f x with g x, where x is fresh for f and g. Apply 3 to σf and σg, obtaining y. Change σ just at x to give y. The induction hypothesis gives (σf) y ↓ (σg) y, so cancellation gives σf ↓ σg. We never rename an R path.

The identity substitution now gives a join for every strong equation. Hence ≃ implies ≈. The reverse direction follows from soundness. The ends of any R fork satisfy ≃ and therefore meet. See [the checked extraction and equivalence](Strong/JoinCriterion.lean).

## 3. Repairing only the outer bracket

A bracket policy A chooses one output for each variable x and term t. It can use any applicable K, I or eta clause from Section 1. At any application it may instead use S with two recursively permitted outputs, even when an optimization would apply. These choices need not be consistent across different inputs. A policy is allowed when every output satisfies these clauses. In Lean, this means `Allowed A`, or `∀ x t, Choice x t (A x t)`. Use A on both ends of every lifted step. Keep both application contexts, the ordinary contractions, merge and shrink. Call this system R(A).

**Theorem 2.** Every allowed policy gives exactly the strong equations. No eta assumption is needed for this claim.

Indeed, every permitted output u of abstracting t over x omits x and satisfies u x ↠ t using ordinary steps. Both facts follow by induction on the choice. In the original strong system, lifting the path under [x] gives a path from u to [x]t. In R(A) there is also a path from u to [x]t. First optimize the children of each S node. Apply merge if both are constant, or shrink if eta applies. Otherwise the S result already agrees.

Consequently one can transfer a lifted step in either direction as a zigzag. Change the brackets at both ends using these paths, and lift the inner zigzag with the destination bracket. Merge and shrink themselves hold strongly by applying to a fresh variable, contracting and abstracting again. This proves the claim by induction and extends David’s Theorem 12.

**Corollary.** Suppose an allowed A returns f on input f x whenever x # f. If f x and g x meet at d, lift both paths with A. They start at f and g and end at A x d. Theorem 1 gives confluence.

The following concrete choice needs only one eta test per invocation.

    A x (f x) = f      when x # f
    A x t     = B x t  in every other case.

Here are two inputs from Section 1 with x # y. P is the original source of the fork.

    Input        Plain B       Outer A      Standard [x]
    I (y x)      P             P            S (K I) y
    y x          S (K y) I     y            y

The [Lean proof](Strong/BracketPolicy.lean) identifies R(B) with David’s contextual auxiliary relation, which fails the test. R(A) changes the bracket in rule 4. In R(A), lifting the last path in Section 1 reduces S (K I) y to y. The former obstruction disappears. We have changed the relation and preserved the equations.

## 4. One chosen name per term

**Theorem 3.** Let A be allowed as in Section 3. Suppose that for every f there is some z with z # f and A z (f z) = f. Every strong step can then be carried out by a finite R(A) path. Confluence of R(A) then follows from the already verified development proof of strong confluence.

**Proof.** Prove the simulation after any simultaneous substitution σ by induction on the strong step. Ordinary steps and application are immediate. For the lifted case, let the inner step be u → v. Write F = σ([x]u) and G = σ([x]v). Pick a successful name z for F alone. This name is also fresh for G. Strong steps introduce no new variables, and substitution preserves inclusion of variable sets.

Let τ agree with σ except that it sends x to z. Then F = `[z] (τu)` and G = `[z] (τv)`. These identities follow by induction on bracket formation. Freshness keeps each occurrence of the new hole separate from the images of all other variables. In particular, no image of another variable occurring in u or v can contain z.

Apply F to z, then use the induction hypothesis under τ. This gives F z ↠ τu ↠ τv. Lift with A and optimize the result by Theorem 2.

    F = A z (F z) ↠ A z (τv) ↠ [z](τv) = G.

The target never has to accept the name z. Now the ends of any R(A) fork satisfy ≃. Use the [repaired development proof](Strong/David.lean) to find a strong join and simulate both paths. The simulation itself uses neither confluence proof.

**Example.** Choose the index just above the largest variable in f, or zero if f is closed. Use eta only for that index, and B elsewhere. Take y and w of indices 0 and 1 and put F = S (K I) (K y w). The chosen successful indices for F and y are respectively 2 and 1. Let z have index 2. Apply the ordinary rules and lift the entire path with z.

    F z → K I z (K y w z) → I (K y w z) → K y w z → y z
    F ↠ S (K y) I → y

Since z is the wrong name for y, the lifted target contains an extra S. The explicit shrink step removes it. Lean [checks both the path and the absence of a shared name](Strong/OneName.lean).

**Scope.** This is a sufficient condition. Necessity and publication priority are not claimed. The analysis builds on Minari and David. The manuscript comparison, remaining gaps and internal AI review are documented in [the source notes](notes/sources.md) and [verification record](REVIEW.md).
