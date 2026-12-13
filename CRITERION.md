# How much eta is enough?

**Three successful inputs in the whole bracket table are enough, and fewer cannot work.** Count a pair (f, x) when x is fresh for f and A x (f x) returns f exactly. In the allowed family of Section 3, confluence forces three such pairs with different terms and different names. One bracket achieves this minimum. Changing a single other output destroys confluence while keeping every answer on f x unchanged.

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

**Is this necessary?** No. A policy can miss every fresh name for K and almost every other term. We can determine the exact minimum over the family in Section 3.

## 5. Three successful inputs suffice

Count (f, x) as a **success** if x # f and A x (f x) = f as syntax. The count concerns the root output. A choice made for a child inside a split need not be the output of A on that child. There is no assumption that A respects permutations of names.

**Theorem 4.** A confluent allowed policy exists with precisely the following three successes. Here a, b, c are the particular variables numbered 0, 1, 2. They do not range over terms or names.

| Name | Body | Output |
|---|---|---|
| a | S a | S |
| b | S a b | S a |
| c | S a b c | S a b |

Use David’s plain B on every other input. At a fresh application B x (f x) = S (K f) I, a strictly larger tree than f. Thus these three entries exhaust the successes. They give one decisive step. Lift the ordinary contraction S a b c → a c (b c) under c, then b, then a.

    S → B a (B b (B c (a c (b c)))) = M(S).

The left endpoint uses the three special entries. The right endpoint uses the plain algorithm each time. M(S) is the marked S from [the development proof](PROOF.md). This rule expands S wherever it occurs, including at the left of an application. It can also be undone. The repair introduces a cycle.

**More generally**, suppose an allowed A has arbitrarily large indices z for which A z t = B z t for every t. Suppose also that S reaches M(S) in R(A). Then every original strong step is a path in R(A). Theorem 2 and strong confluence give confluence of R(A).

For the proof, take the contextual plain rules and add S → M(S). Close the extra rule under application and B too. Call the resulting paths E. Every E path can be implemented in R(A), even after any substitution. Induct on the path construction. M(S) is closed. To lift under B, choose an index z with A z = B z fresh for both substituted bracket outputs. As in Section 4, override the substitution at the hole to return z. This gives the two substituted outputs exactly after lifting with A z. We never rename a path of R(A). For the table above, every index from 3 onward works. See [ThreeTests.lean](Strong/ThreeTests.lean).

## 6. Why expanding S is enough

We show that every strong step is an E path. For a fresh x, the marked S gives the following paths by applying it to zero, one or two arguments.

    S       ↠ B x (S x)
    S p     ↠ B x (S p x)
    S p q   ↠ B x (p x (q x))

For the last path choose distinct fresh holes y and x. Applying M(S) to p gives B y (B x (p x (y x))). Applying the result to q gives the required output. These applications use ordinary SKI steps for the plain bracket. The first two paths follow by optimizing the inner brackets while leaving the outer one plain.

Induct on a strong step while retaining how it acts. Each step admits one of five descriptions. It is an identity, an ordinary root contraction, an application context on the left or right with a smaller described step, or a general E path from S, S p or S p q. A left context also records that no new variables occur in its changed child. This follows by induction on the original step. Each description gives an E path.

Only abstraction needs explanation. For u → v we want such a description of [x]u → [x]v.

- **Constant.** If x # u, it also misses v. Put the inner step under K. If u is x, only an identity description is possible.
- **Split.** Write u = r s, p = [x]r and q = [x]s. The last displayed path takes S p q to B x (p x (q x)). Inside B apply p and q to recover r and s by ordinary steps, follow the inner path to v and optimize B x v to [x]v. The whole path starts at S p q.
- **Eta.** Write u = f x with x # f. A contraction of I x, K p x or S p q x returns f after canonical abstraction. A step in f keeps its smaller description. A step on the variable x can only give an identity. A remaining general path from f x must start at S x or S p x. Thus f is S or S p. Use the first or second displayed expansion, lift the path under B and optimize its target.

This proves the simulation without confluence. For example S (K I) has no successful name in the three-entry table. It still reaches I. Apply to two fresh variables, contract to their application and abstract both again in the strong system. The simulation carries that path over. Ruling out a bracket that directly returns S (K I) misses the possible change in its left child S. See [Expansion.lean](Strong/Expansion.lean) and [the checked example](Strong/ThreeTests.lean).

## 7. Why two can never suffice

**Theorem 5.** Every allowed policy giving confluence has three successful pairs with pairwise distinct terms and pairwise distinct names. This includes policies that make arbitrary permitted choices below a split.

Call three successes a chain if they are (H, x), (H x, y), (H x y, z) for H equal to S or K. Freshness makes the names distinct. We first show that a step changing either constant forces a chain.

A tree made solely from variables and application has no step. An allowed bracket giving such a tree must use eta. Its body is again a variable tree, so induction on a step excludes this case as well.

Follow H, then H x if its first test succeeded, then H x y if both preceding tests succeeded. Induction on a step from these terms gives an unchanged result, a chain, or the ordinary contraction K x y → x. A changed left child would already force a chain. Arguments are variables. A bracket producing a tracked prefix without eta has an inert body. For K x this body is x. For S x y both component outputs are variables, so the body is a variable tree. An eta output moves the induction to the next prefix or completes a chain. Closing K x y → x at y gives K x again, since y # x forces A y x = K x. In particular, changing S or K forces a chain.

Now let v be any variable tree. In the strong system,

    S (K (K v)) ↠ K (K v).

Apply the left side to two fresh variables and contract to v, then abstract in reverse order. By Theorem 2, confluence of R(A) forces a join. The two terms are distinct, so at least one path must change its term. Absent a chain, both constants stay fixed. The only possible escape is a success on K v, K (K v) or S (K (K v)). In fact, none is a split output, and a constant bracket can only pass on a change in its body. In particular, the outer S has only one argument.

Take v to be the left-associated application of all variables from 0 through n. Each candidate contains them all. Its largest index is n and the successful name must exceed n. Either a chain appears, or we can repeat with n larger than every preceding index and name. Three rounds suffice. Thus the lower bound holds even for policies with infinitely many successes. If the successful terms or names have bounded indices, a chain is forced. See [Minimum.lean](Strong/Minimum.lean).

## 8. The same successful inputs can give opposite results

**Theorem 6.** Two allowed policies can agree on every input (x, f x), even without freshness, and differ on confluence.

Keep the three-entry table. Change only the output on (c, a c (b c)) to S a b. This split uses eta in both children. The right child of the body is an application, so the change cannot affect any input (x, f x). But the lifted S contraction in Section 5 now gives S → S.

In fact, the modified paths are exactly the contextual plain paths. Arbitrarily large plain names still implement the latter. Conversely, induct on a modified step. For a bracket lift whose source is plain, lift the inner plain path under B, then shrink to the chosen target. Each of the four special outputs is reachable from its plain version by one or two shrinks. For the exceptional sources, S a and S a b are plain-normal, as is the variable tree a c (b c). The only nonempty plain path from S a b c contracts to that variable tree. Both ends give the same new output under c.

Thus the original unjoinable fork returns. Lean proves equality of the two path relations and the failure of confluence in [SameTests.lean](Strong/SameTests.lean).

**Scope.** Three is the exact minimum in this family. It does not give a sufficient count by itself. The upper construction deliberately depends on the spelling of three names. Requiring invariance under renaming changes the problem. The exact criterion for joins in Section 2 still applies. These results build on David and Minari. See [the sources](notes/sources.md) and [verification record](REVIEW.md). No publication priority is claimed.
