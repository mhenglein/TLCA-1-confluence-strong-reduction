import Strong.Minimum
import Strong.Pattern

/-! Counting patterns up to permutation. A size bound alone forces a chain. -/
namespace Strong.JoinCriterion
open Term David Minimum

def Permutes (r : Nat → Nat) := Renames r ∧ ∀ n, ∃ m, r m = n

private def exchange (i j n : Nat) := if n = i then j else if n = j then i else n

private theorem twice (i j n : Nat) : exchange i j (exchange i j n) = n := by
  by_cases h : n = i
  · subst n; by_cases e : j = i <;> simp [exchange,e]
  by_cases e : n = j
  · subst n; simp [exchange,h]
  simp [exchange,h,e]

private theorem transposition (i j : Nat) : Permutes (exchange i j) := by
  refine ⟨?_, fun n => ⟨_,twice i j n⟩⟩
  intro u v h
  simpa only [twice] using congrArg (exchange i j) h

/-- Swapping two absent names leaves the term itself untouched. -/
private theorem exchange_fresh {x y f} (hx : occ x f = false) (hy : occ y f = false) :
    relabel (exchange x y) f = f := by
  unfold relabel
  induction f with
  | var i =>
    simp [occ] at hx hy
    simp [inst, exchange, Ne.symm hx, Ne.symm hy]
  | app a b ia ib =>
    simp only [occ, Bool.or_eq_false_iff] at hx hy
    rw [inst, ia hx.1 hy.1, ib hx.2 hy.2]
  | _ => rfl

def Symmetric (A : Nat → Term → Term) : Prop :=
  ∀ r, Permutes r → ∀ x t, A (r x) (relabel r t) = relabel r (A x t)

theorem uniform_symmetric : Symmetric uniform := fun _ p => uniform_relabel p.1

/-- Within a given term, a symmetric policy must accept either all fresh names or none. -/
theorem all_fresh {A : Nat → Term → Term} (sym : Symmetric A) {f x y}
    (p : Hit A f x) (hy : occ y f = false) : Hit A f y := by
  have e := sym _ (transposition x y) x (f ◇ var x)
  change A (exchange x y x) (relabel (exchange x y) f ◇ var (exchange x y x)) =
    relabel (exchange x y) (A x (f ◇ var x)) at e
  rw [p.2, exchange_fresh p.1 hy, show exchange x y x = y by simp [exchange]] at e
  exact ⟨hy,e⟩

private theorem nextName {r : Nat → Nat} (h : Permutes r) (i a : Nat) :
    ∃ s, Permutes s ∧ s i = a ∧ ∀ j, j ≠ i → r j ≠ a → s j = r j := by
  let t := exchange (r i) a
  have e : Permutes t := transposition _ _
  refine ⟨fun j => t (r j), ⟨?_,?_⟩, by simp [t,exchange], ?_⟩
  · intro j k q; exact h.1 (e.1 q)
  · intro n
    obtain ⟨u,rfl⟩ := e.2 n
    obtain ⟨j,rfl⟩ := h.2 u
    exact ⟨j,rfl⟩
  · intro j ji ja
    have ne : r j ≠ r i := fun q => ji (h.1 q)
    simp [t,exchange,ne,ja]

/-- Each successful input is a permutation of a literal success, and conversely. -/
theorem uniform_orbits {f x} : Hit uniform f x ↔
    ∃ r g y, Permutes r ∧ Hit three g y ∧ f = relabel r g ∧ x = r y := by
  constructor
  · intro h
    rcases uniform_exact.mp h with ⟨fresh, rfl | ⟨a,rfl⟩ | ⟨a,b,ab,rfl⟩⟩
    · exact ⟨_, _, _, transposition 0 x, three_exact.mpr (.inl ⟨rfl,rfl⟩), rfl, by simp [exchange]⟩
    · simp [occ] at fresh
      obtain ⟨r,p,v,w⟩ := nextName (transposition 0 a) 1 x
      have r0 : r 0 = a := by rw [w 0 (by decide) (by simp [exchange, Ne.symm fresh])]; simp [exchange]
      refine ⟨r, _, _, p, three_exact.mpr (.inr (.inl ⟨rfl,rfl⟩)), ?_, v.symm⟩
      simp [relabel,inst,r0]
    · simp [occ] at fresh
      obtain ⟨r,p,v,w⟩ := nextName (transposition 0 a) 1 b
      have r0 : r 0 = a := by rw [w 0 (by decide) (by simp [exchange,ab])]; simp [exchange]
      obtain ⟨s,q,z,d⟩ := nextName p 2 x
      have s0 : s 0 = a := (d 0 (by decide) (by rw [r0]; exact Ne.symm fresh.1)).trans r0
      have s1 : s 1 = b := (d 1 (by decide) (by rw [v]; exact Ne.symm fresh.2)).trans v
      refine ⟨s, _, _, q, three_exact.mpr (.inr (.inr ⟨rfl,rfl⟩)), ?_, z.symm⟩
      simp [relabel,inst,s0,s1]
  · rintro ⟨r,g,y,p,h,rfl,rfl⟩
    have u : Hit uniform g y := by
      rcases three_exact.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩
    refine ⟨(occ_relabel p.1 y g).trans u.1, ?_⟩
    change uniform (r y) (relabel r (g ◇ var y)) = _
    rw [uniform_relabel p.1, u.2]

/-- Mass is constant on every orbit, even under noninjective renamings. -/
theorem mass_relabel (r : Nat → Nat) (t : Term) : mass (relabel r t) = mass t := by
  unfold relabel
  induction t with
  | app a b ia ib => simp only [inst, mass, ia, ib]
  | _ => rfl

variable {A : Nat → Term → Term}

/-- Confluence and permutation invariance force arbitrarily large successful indices.
The same term works at every fresh name. -/
theorem infinitely_many_names (ok : Allowed A) (cr : Confluent (WithBracket A))
    (sym : Symmetric A) : ∃ f, ∀ n, ∃ x, n < x ∧ Hit A f x := by
  obtain ⟨f,_,_,_,_,_,p,_⟩ := minimum_three ok cr
  refine ⟨f,fun n => ⟨max (bound f) n + 1, by omega, all_fresh sym p (occ_bound ?_)⟩⟩
  omega

theorem chain_or_mass (ok : Allowed A) (cr : Confluent (WithBracket A)) (n : Nat) :
    Chain A ∨ ∃ f x, Hit A f x ∧ n < mass f := by
  have large : n < mass (listVars n) := by
    induction n with
    | zero => exact Nat.zero_lt_succ _
    | succ n ih => rw [listVars, mass, mass]; omega
  rcases chain_or_test ok cr (listVars_tree n) with c | ⟨f, x, hit, pos⟩
  · exact .inl c
  refine .inr ⟨f,x,hit,?_⟩
  rcases pos with rfl | rfl | rfl <;> simp only [mass] <;> omega

theorem minimum_mass (ok : Allowed A) (cr : Confluent (WithBracket A)) :
    ∃ f g h x y z, Hit A f x ∧ Hit A g y ∧ Hit A h z ∧ mass f < mass g ∧ mass g < mass h := by
  have chain : Chain A → ∃ f g h x y z, Hit A f x ∧ Hit A g y ∧ Hit A h z ∧
      mass f < mass g ∧ mass g < mass h := by
    rintro ⟨H,x,y,z,_,a,b,c⟩
    exact ⟨_,_,_,_,_,_,a,b,c,by simp only [mass]; omega,by simp only [mass]; omega⟩
  rcases chain_or_mass ok cr 0 with e | ⟨f,x,p,_⟩
  · exact chain e
  rcases chain_or_mass ok cr (mass f) with e | ⟨g,y,q,fg⟩
  · exact chain e
  rcases chain_or_mass ok cr (mass g) with e | ⟨h,z,u,gh⟩
  · exact chain e
  exact ⟨_,_,_,_,_,_,p,q,u,fg,gh⟩

/-- Even if names are ignored, no two representative terms can cover all successes. -/
theorem minimum_orbits (ok : Allowed A) (cr : Confluent (WithBracket A)) (u v : Term) :
    ∃ f x, Hit A f x ∧ ∀ r, f ≠ relabel r u ∧ f ≠ relabel r v := by
  have miss {f x} (h : Hit A f x) (e : mass f ≠ mass u ∧ mass f ≠ mass v) :
      ∃ f x, Hit A f x ∧ ∀ r, f ≠ relabel r u ∧ f ≠ relabel r v := by
    refine ⟨_,_,h,fun r => ⟨?_,?_⟩⟩
    · exact fun g => e.1 ((congrArg mass g).trans (mass_relabel r u))
    · exact fun g => e.2 ((congrArg mass g).trans (mass_relabel r v))
  obtain ⟨a,b,c,_,_,_,p,q,t,h,k⟩ := minimum_mass ok cr
  have decideSize (a : Term) : (mass a ≠ mass u ∧ mass a ≠ mass v) ∨
      mass a = mass u ∨ mass a = mass v := by
    by_cases i : mass a = mass u
    · exact .inr (.inl i)
    by_cases j : mass a = mass v
    · exact .inr (.inr j)
    exact .inl ⟨i,j⟩
  rcases decideSize a with i | i
  · exact miss p i
  rcases decideSize b with j | j
  · exact miss q j
  apply miss t
  rcases i with i | i <;> rcases j with j | j <;> constructor <;> intro e <;> omega

end Strong.JoinCriterion
