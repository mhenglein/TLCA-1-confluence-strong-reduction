# Two direct proofs of confluence for strong SKI reduction

## A fork you can check by hand

Take any term a. Application groups to the left. Both ways of starting at S K I a end at a.

    S K I a  →  K a (I a)  →  a
    S K I a  →  I a        →  a

The first line uses the ordinary S and K contractions. The first step of the second line is the interesting one. Choose a variable x. The reduction K x x → x yields `[x](K x x) → [x]x`. These two brackets are S K I and I. We can perform that step to the left of a.

This example uses the distinguishing rule of [TLCA Problem 1](https://tlca.di.unito.it/opltlca/opltlcasu8.html). See [the checked example](Strong/Examples.lean). The general theorem allows any finite reduction paths, even on terms with infinite reductions.

## The exact question

A term is a variable, I, K, S, or an application. Variables are indexed by natural numbers. I is primitive. A variable is *fresh* for a term when it does not occur in it. Brackets are functions computing ordinary terms. No binder is added to the syntax.

For the abstraction of a term over x, use the first applicable row.

| Input | Output of [x] | Condition |
|---|---|---|
| t | K t | x fresh for t |
| x | I | Always |
| f x | f | x fresh for f |
| a b | S ([x]a) ([x]b) | Remaining case |

The third row is the eta shortcut. Write → for the least relation with the following rules.

    I a       → a
    K a b     → a
    S a b c   → a c (b c)
    a → b     implies   a c → b c,   c a → c b,   [x]a → [x]b.

Write →* for zero or more steps. The theorem says that if t →* a and t →* b then some d satisfies a →* d and b →* d. We make no assumption that t terminates or that a and b are closed. [Core.lean](Strong/Core.lean) defines precisely this relation.

Three elementary facts recur in the proofs.

1. The variable x is absent from [x]t. Other variables are preserved.
2. ([x]t) u →* t[x:=u]. Induct on t. The K and I cases each use one step. In the eta case the expression already has the required form. The last case uses S and the two induction hypotheses.
3. If x is fresh for a and b and a x →* b x, lifting that path under [x] gives a →* b. If the two applications merely reduce to the same r, lifting both paths gives the common reduct [x]r.

Hindley and Seldin give reflexivity and transitivity as rules of their deductive system. [The checked correspondence](Strong/Specification.lean) proves that this system gives exactly →*. One induction interprets each deduction as a path. The converse turns a step into a deduction, then uses transitivity along a path.

The [shared elementary lemmas](Strong/Basic.lean) use neither of the following confluence proofs.

## Minari's proof by eliminating transitivity

This route specializes [Pierluigi Minari's 2009 argument](https://doi.org/10.1007/s00153-008-0109-z) to I, K and S. It retains his analytic rules, proof-size measure, substitution, multiple-hole lemma and extraction. The organization of the central induction differs from the paper.

### An equality which carries a join

A *head step* contracts I, K or S at the left edge, possibly before any number of extra arguments. For example S a b c d goes to a c (b c) d. There is at most one head step out of a term. The arity of its first symbol fixes where to contract.

Write J(a,b) for a proof using the following rules. In Lean this abbreviates `Analytic a b`, which means `∃ n, J n a b`. The index counts head introductions and uses of Ext. There is no transitivity rule.

- An atom equals itself. Repeated application gives t = t for every term. Lean uses this derived rule directly.
- From J(a,a′) and J(b,b′), derive J(a b,a′ b′).
- If a has a head step to a′, we may replace a′ by a on either side of an already proved equality.
- From J(a x,b x) derive J(a,b) when x is fresh for a and b. Call this rule Ext.

Every such proof yields a common reduct. Use the term itself at reflexivity. Combine two common reducts by application. At a head introduction, prepend the head step on the affected side. At Ext use fact 3. This is Minari's extraction lemma, checked in [J.extract](Strong/Minari/Base.lean).

The difficulty is composing two such proofs. Assuming this composition from the start would leave the main problem unsolved.

### Head inversion

Count the head introductions and Ext rules in a proof. Application adds the counts of its premises. Ordinary substitution preserves the count. If we replace variables by *different* but J-related terms on the two sides, the new proof still exists, though the count may grow. Prove both statements by induction, substituting a fresh variable for the eigenvariable of Ext. An eigenvariable is the temporary fresh variable in the premise. In particular, removing a final Ext lets us apply both functions to any argument at strictly smaller count.

Suppose a has a head step to u and J(a,r). We prove J(u,r). Induct on the count and, within a fixed bound, on the proof. Reflexivity uses right introduction. Left introduction has to contract the same head. Right introduction can be restored after induction. For Ext take a fresh variable and apply inversion to the smaller premise with the head step extended by that variable.

If the last rule is application and the redex is already in its left premise, invert there. Otherwise the last argument completes the redex. Inspect the proofs for the successive prefixes of I a, K a b or S a b c. An unsaturated prefix has no head step, so left introduction is impossible. A right introduction moves out across the trailing arguments. This leaves a smaller proof to invert. If all prefixes are assembled by application and reflexivity, apply the argument equalities directly to the contractum. For S this uses the proof for c twice.

The remaining case is Ext at a proper prefix. For example, suppose J(S a,f) ends in Ext, and the other premises give J(b,b′) and J(c,c′). Open Ext on a fresh z. Append the last argument proof. The count in J(S a z c,f z c′) is strictly smaller. Invert to get J(a c (z c),f z c′). Parallel substitution using J(b,b′) gives J(a c (b c),f b′ c′). The same operation at each of the six possible unsaturated prefixes is in [Inversion.lean](Strong/Minari/Inversion.lean). No bound is required after parallel substitution.

### Moving a replacement through a proof

Let C be any application tree with zero, one or several marked holes. We want

    J(t,s)  and  J(C[s],r)  imply  J(C[t],r).

First suppose we can do the replacement when the hole is the head of a nonempty string of arguments, with no change to those arguments. This simpler property suffices.

For a bare hole, append a fresh variable on both sides of J(s,r), perform the assumed replacement and use Ext. In particular this gives J(t,s) by taking r = s. For a general C, induct on the count and then the proof of J(C[s],r). Reflexivity uses application to put J(t,s) into all holes. Application splits the holes between the two premises. A right introduction simply stays on the right. For Ext, open the premise with a variable also fresh for C[t], apply induction and restore Ext.

The remaining rule contracts a head redex on the left. If all affected holes lie in arguments, the contraction leaves holes in the contractum. K may erase them and S may copy them. Apply induction there, then put the head back. If a hole supplies a proper head prefix, first leave that one prefix unchanged. Replace the holes in the arguments as before. Finally change the head prefix using the assumed property. At least one argument remains, since a bare hole was handled separately. [Head.factor](Strong/Minari/Factor.lean) checks this split, including the cases of partially applied S.

Now prove the multiple-hole lemma by induction on the first proof. Application changes one component and then the other. Head introduction on the left uses the preceding argument with ordinary introduction at the head. On the right it uses head inversion. At Ext, instantiate the smaller premise with the first remaining argument. Its multiple-hole property handles any trailing arguments. The count has decreased even when the argument is large.

This single argument handles both directions of head replacement. Minari's Sections 3.2 and 3.3 instead use marked inversion and a separate elimination theorem for one-sided proofs. The specialization here avoids those intermediate statements. The bare-hole instance of [replacement](Strong/Minari/Elimination.lean) gives transitivity. Eliminating cuts from subproofs first handles a full proof with cuts anywhere, including below Ext.

### Returning to strong reduction

Using head introduction and application, derive J(([x]a) x,a) by induction on a. Given J(a,b), symmetry and the proved transitivity give J(([x]a) x,([x]b) x). Ext now yields J([x]a,[x]b). Thus every strong step and every finite path gives a J proof. Reverse one arm of a peak, compose with the other and extract a common reduct. This proves [Minari.confluence](Strong/Minari.lean).

## David's argument and a repair

### What happens in the original auxiliary system

[René David's manuscript](https://arxiv.org/pdf/0905.2545) replaces [x] by Bx, which omits only the eta shortcut. Definition 10 adds two rules to ordinary SKI contraction and lifting under Bx.

    S (K a) (K b)  →  K (a b)
    S (K a) I      →  a

The first compensates for a variable disappearing. The second performs eta explicitly. Both are valid multi-step reductions in the original system. To see this, apply the two left sides to a fresh x, contract S and the K and I redexes, and lift the results under [x].

David first compares the equations of the two systems. Indeed, Bx a reduces to [x]a in each system, by induction on a. This allows a lifted step in either system to be simulated by a zigzag in the other. [Theorem 12](Strong/David/Auxiliary.lean) checks without a confluence premise.

He then removes the explicit eta rule. He labels occurrences of S, K and I to specify which redexes may contract. A further bit on S records an abstraction. He permits multiple encodings of an abstraction and uses *fair terms* to track the partially distributed argument of an application. His intended steps are termination and local confluence of the marked reductions, confluence on fair terms, extension of labels to cover a competing reduction, and removal of marks to obtain Proposition 42. Lemma 44 then aims to commute the omitted rules past that relation. Finally Lemmas 46 and 47 would carry directed joins back to the original reduction.

This chain cannot be replayed literally under ordinary application contexts. In particular,

    S (K I) (S (K y) I)  →  S (K y) I  →  y
    S (K I) (S (K y) I)  →  S (K I) y.

The two ends are distinct auxiliary normal forms. The first step above lifts I (y x) → y x under Bx. The second line shrinks the right argument. In the original system S (K I) y →* y by applying both sides to a fresh variable and using fact 3. The [detailed checks](notes/david-peak.md) cover the failure of both claims in Lemma 44, the counterexample to Theorem 13 and two weaker replacements for the label lemmas. These are claims about the inspected manuscripts. The TLCA assertion itself survives.

### Keep abstraction marks intact

The repair keeps David's B and his idea of developing selected redexes, but changes which reductions are allowed on a marked representation. Its proof uses the [parallel beta-eta pattern](https://doi.org/10.1006/INCO.1995.1057). All terms remain SKI trees. There is no imported or assumed confluence result. The marked fragment has the same structural behavior as variables, application and abstraction in a binder calculus. This resemblance matters when judging directness. Minari's proof has no such encoding.

Use a relation between two SKI terms. The first carries the marks. The second is the *readback*, meaning the term we want in the original system. Generate exactly these pairs.

    (x, x)
    (a b, u v)       from (a, u) and (b, v)
    (Bx a, [x]u)     from (a, u)

There is no separate rule for a bare K or S. Call a first component a code. Every original term t has a code M(t). Preserve variables and application. For distinct x, y, z use

    M(I) = Bx x
    M(K) = Bx By x
    M(S) = Bx By Bz (x z (y z)).

Readback gives I, K and S exactly. For instance `[z](x z (y z))` is S x y, then `[y](S x y)` is S x and `[x](S x)` is S.

Readback is single valued. An abstraction has shape I, K a, or S p q with both p and q abstraction shapes. A code is never K, S or S p. Thus the application of two codes cannot itself have abstraction shape. To compare two abstractions, define evaluation of a shape at u by sending I to u, K a to a, and S p q to the application of the two evaluations. Evaluating Bx a at u gives a[x:=u]. In particular, evaluating at x recovers a. Two equal abstractions can therefore be opened on the same fresh variable. Induction on the first code derivation gives identical readbacks. The [substitution lemmas](Strong/David/Substitution.lean) handle renaming before substitution, and [Code.unique](Strong/David/Code.lean) proves uniqueness.

### One parallel development

Write ⇒ for a development on codes. Variables stay fixed. Develop both children of an application or a body inside Bx. There are also two options to finish a marked redex.

    (Bx a) b   ⇒  a′[x:=b′]     if a ⇒ a′ and b ⇒ b′
    Bx (f x)   ⇒  f′           if x is fresh for f and f ⇒ f′.

In particular, one cannot shrink just a piece of the combinatory pattern implementing a bracket. Every code develops to itself. Substituting related codes on the two sides preserves ⇒. In the abstraction case choose a variable fresh for both substituted codes and open both marks there. In the application contraction case use the evaluation identity above. For eta, a fresh choice z rewrites Bz (f z) as S (K f) I regardless of the previous hole name.

Readback sends every development to a directed strong path. For a marked application first lift the two smaller paths and then use fact 2. For eta the shortcut already identifies the source readback with that of f. This is [Dev.project](Strong/David/Development.lean).

### Why developments have the diamond property

If a ⇒ b and a ⇒ c then b ⇒ d and c ⇒ d for some d. Give I weight two, other atoms weight one, and each application one plus the weights of its parts. Bx a always weighs more than a, including when a is x. Induct on source weight. The application and abstraction cases are disjoint by the code shape argument.

- Two structural choices use the induction hypotheses on the parts. Two application contractions open the same bracket, join the two bodies and the two arguments, then use parallel substitution. Two eta contractions join their function developments.
- Suppose one side develops the application (Bx t) b structurally and the other contracts it. If the structural choice keeps the bracket, join the bodies and arguments. Contract on the structural side and substitute on the other. If it discharges eta, t is f x with x fresh for f. Both outcomes are developments of the smaller application f b. For the contracting side this follows by substituting the argument development into the development of f x.
- Suppose one side keeps the abstraction Bx (f x) and the other discharges eta. If f x develops structurally, join the two developments of f and discharge eta on the first side. Otherwise f is itself By u. The inside contraction gives u′[y:=x]. Closing it again gives By u′ because x was fresh for f and remains fresh for its development. Both outcomes are now developments of the smaller f.

The difficult cases are [app_beta and abs_eta](Strong/David/Diamond.lean). Iterating the diamond first past one path and then past the other gives confluence of ⇒.

### Transporting a peak

Let two codes be related if their development paths meet. This relation is transitive by the confluence just proved. It respects application and Bx. The three marked constants above simulate the ordinary I, K and S contractions by one, two and three completed substitutions respectively. The proof for S chooses its last two variables fresh for the actual arguments.

Now M([x]a) applied to x meets M(a), by induction through the four bracket cases. Closing both sides under Bx and using the eta development proves that M([x]a) meets Bx M(a). Therefore every original step gives meeting codes, including a step under a bracket. The same holds for any two ends of a peak. Read back their common code. Uniqueness of readback and directed projection give the required two paths. See [the transfer lemmas](Strong/David/Transfer.lean) and [David.confluence](Strong/David.lean).

### Which auxiliary paths work

The repaired proof also gives a way to use the very rules of Definition 10. Let A denote one step in that system. For any a and b connected by a zigzag of A steps, some d satisfies all four paths below.

    M(a)  A*  d       M(b)  A*  d
       a  →*  d          b  →*  d

Here M expands the constants. For instance, M(K) is S (K K) I. The direction of the expansion matters. David's shrink rule takes M(K) to K.

To prove the claim, first use Theorem 12 to get a strong zigzag. Each of its steps gives meeting codes. Symmetry and transitivity give a common development descendant c of M(a) and M(b). The two bottom paths go to its unique readback d, as above.

For the top paths, each development is itself a sequence of A steps. The structural cases use application and B. In the contraction case, first develop both operands and then reduce (Bx u) v to u[x:=v] by I, K and S. In the eta case, Bx (f x) is exactly S (K f) I, so shrink and continue. Finally every code reduces to its readback even by Definition 43. Induct on the code, applying the induction hypothesis inside B and then shrinking the remaining eta patterns. This supplies the last path from c to d.

[The checked transfer](Strong/David/Auxiliary.lean) therefore gives confluence again from Theorem 12 and the development diamond. It does not require either final confluence theorem as an input. The top paths need the expansions. Dropping M gives the false auxiliary claim exposed by the fork.

## Comparing the results

For any two original terms, the following statements are equivalent in [Comparison.lean](Strong/Comparison.lean).

- There is a cut-free analytic proof of their equality.
- Their two marked codes have a common development descendant.
- They have a common strong reduct.
- A finite zigzag of strong steps connects them.
- A finite zigzag of contextual Definition 10 steps connects them.

The last equivalence concerns equations only. The auxiliary counterexample shows why it cannot be read as a statement about directed auxiliary joins.

## An extension with independent bracket choices

At any application a b, allow the S construction even when the whole term is constant in x or eta applies. At each subterm independently, also allow the K, I or eta choice whenever its usual side condition holds. When lifting a step a → b, the source and target may make different choices. Keep both application contexts. This defines [Flexible](Strong/Choices.lean).

For example, with x fresh for f, lift I (f x) → f x. We can use S (K I) f at the source. The target may be f or S (K f) I. The latter reduces strongly to f. [Examples.choices](Strong/Examples.lean) checks this for every such f.

For any permitted result u of abstracting a, x is fresh for u and u x →* a. Prove both by induction on the choices. Lift this last path under [x] to obtain u →* [x]a. Thus a single flexible step has a strong join. In the bracket case, if the inner endpoints reach w, both outer endpoints reach [x]w. No confluence assumption is needed for this single-step assertion. The same proof handles the contextual auxiliary relation, using the two derived contractions at the start of the David section.

Strong joinability is transitive by either confluence proof. The Lean proof of the mixed theorem uses David.confluence. This extension is an application of confluence. Therefore even two paths alternating flexible steps with auxiliary steps have a common reduct using only the original strong steps. More generally, if a relation can implement every original step by a finite path and each of its steps is simulated by a finite mixed path, it is confluent. This includes Flexible and the mixed system. It does not assert confluence for a fixed unoptimized bracket alone.

This is a checked extension of the statement studied here. No claim of publication priority is made.

## What happens with a fixed choice?

The mixed result gives joins by the original strong steps. A fixed bracket algorithm may have fewer available steps. Do the paths meet using only that algorithm’s rules? For David’s contextual system with merge and shrink, [the fresh-variable criterion](CRITERION.md) answers this exactly. It gives a repair using one eta check per bracket. The same note proves that three successful inputs in the entire table suffice, that fewer cannot work, and that the successful inputs alone cannot determine confluence.
