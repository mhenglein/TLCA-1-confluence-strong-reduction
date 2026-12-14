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

theorem Symmetric.map {A : Nat → Term → Term} (sym : Symmetric A) {r f x}
    (p : Permutes r) (h : Hit A f x) : Hit A (relabel r f) (r x) := by
  refine ⟨(occ_relabel p.1 x f).trans h.1, ?_⟩
  change A (r x) (relabel r (f ◇ var x)) = _
  rw [sym r p, h.2]

/-- Within a given term, a symmetric policy must accept either all fresh names or none. -/
theorem all_fresh {A : Nat → Term → Term} (sym : Symmetric A) {f x y}
    (p : Hit A f x) (hy : occ y f = false) : Hit A f y := by
  have h := sym.map (transposition x y) p
  rwa [exchange_fresh p.1 hy, show exchange x y x = y by simp [exchange]] at h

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

private theorem twoNames {i j a b : Nat} (ij : i ≠ j) (ab : a ≠ b) :
    ∃ r, Permutes r ∧ r i = a ∧ r j = b := by
  obtain ⟨r, p, e, d⟩ := nextName (transposition i a) j b
  exact ⟨r, p, by rw [d i ij (by simp [exchange, ab])]; simp [exchange], e⟩

/-- Transport all three successive returns, with arbitrary distinct names. -/
theorem Symmetric.fill {A : Nat → Term → Term} (sym : Symmetric A) {i j k}
    (p : Hit A S i) (q : Hit A (S ◇ var i) j) (t : Hit A (S ◇ var i ◇ var j) k)
    {f x} (h : Hit uniform f x) : Hit A f x := by
  rcases uniform_exact.mp h with ⟨fresh, rfl | ⟨a, rfl⟩ | ⟨a, b, ab, rfl⟩⟩
  · exact all_fresh sym p fresh
  · have v := sym.map (transposition i a) q
    rw [show relabel (exchange i a) (S ◇ var i) = S ◇ var a by simp [relabel, inst, exchange]] at v
    exact all_fresh sym v fresh
  · have ji := q.1
    simp [occ] at ji
    obtain ⟨r, e, ri, rj⟩ := twoNames (Ne.symm ji) ab
    have v := sym.map e t
    rw [show relabel r (S ◇ var i ◇ var j) = S ◇ var a ◇ var b by simp [relabel, inst, ri, rj]] at v
    exact all_fresh sym v fresh

/-- Each successful input is a permutation of a literal success, and conversely. -/
theorem uniform_orbits {f x} : Hit uniform f x ↔
    ∃ r g y, Permutes r ∧ Hit three g y ∧ f = relabel r g ∧ x = r y := by
  constructor
  · intro h
    rcases uniform_exact.mp h with ⟨fresh, rfl | ⟨a,rfl⟩ | ⟨a,b,ab,rfl⟩⟩
    · exact ⟨_, _, _, transposition 0 x, three_exact.mpr (.inl ⟨rfl,rfl⟩), rfl, by simp [exchange]⟩
    · simp [occ] at fresh
      obtain ⟨r,p,r0,v⟩ := twoNames (show 0 ≠ 1 by decide) (Ne.symm fresh)
      refine ⟨r, _, _, p, three_exact.mpr (.inr (.inl ⟨rfl,rfl⟩)), ?_, v.symm⟩
      simp [relabel,inst,r0]
    · simp [occ] at fresh
      obtain ⟨r,p,r0,v⟩ := twoNames (show 0 ≠ 1 by decide) ab
      obtain ⟨s,q,z,d⟩ := nextName p 2 x
      have s0 : s 0 = a := (d 0 (by decide) (by rw [r0]; exact Ne.symm fresh.1)).trans r0
      have s1 : s 1 = b := (d 1 (by decide) (by rw [v]; exact Ne.symm fresh.2)).trans v
      refine ⟨s, _, _, q, three_exact.mpr (.inr (.inr ⟨rfl,rfl⟩)), ?_, z.symm⟩
      simp [relabel,inst,s0,s1]
  · rintro ⟨r,g,y,p,h,rfl,rfl⟩
    have u : Hit uniform g y := by
      rcases three_exact.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩
    exact uniform_symmetric.map p u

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
    Chain A ∨ ∃ f x, Hit A f x ∧ n < mass f :=
  (chain_or_large_hit ok cr n).imp_right fun ⟨_, _, p, m, _⟩ => ⟨_, _, p, m⟩

theorem minimum_mass (ok : Allowed A) (cr : Confluent (WithBracket A)) :
    ∃ f g h x y z, Hit A f x ∧ Hit A g y ∧ Hit A h z ∧ mass f < mass g ∧ mass g < mass h := by
  obtain ⟨_, _, _, _, _, _, a, b, c, i, j, _⟩ := minimum_separated ok cr
  exact ⟨_, _, _, _, _, _, a, b, c, i, j⟩

/-- Three increasing weights escape any two representative terms. -/
theorem outside_two {P : Term → Nat → Prop} {a b c x y z} (p : P a x) (q : P b y) (t : P c z)
    (i : mass a < mass b) (j : mass b < mass c) (u v : Term) :
    ∃ f w, P f w ∧ ∀ r, f ≠ relabel r u ∧ f ≠ relabel r v := by
  have miss : ∃ f w, P f w ∧ mass f ≠ mass u ∧ mass f ≠ mass v := by
    by_cases m : mass a = mass u ∨ mass a = mass v
    · by_cases n : mass b = mass u ∨ mass b = mass v
      · rcases m with m | m <;> rcases n with n | n <;> exact ⟨_, _, t, by omega, by omega⟩
      · exact ⟨_, _, q, fun e => n (.inl e), fun e => n (.inr e)⟩
    · exact ⟨_, _, p, fun e => m (.inl e), fun e => m (.inr e)⟩
  obtain ⟨f, w, hit, l, r⟩ := miss
  exact ⟨f, w, hit, fun s =>
    ⟨fun e => l ((congrArg mass e).trans (mass_relabel s u)),
     fun e => r ((congrArg mass e).trans (mass_relabel s v))⟩⟩

/-- Even if names are ignored, no two representative terms can cover all successes. -/
theorem minimum_orbits (ok : Allowed A) (cr : Confluent (WithBracket A)) (u v : Term) :
    ∃ f x, Hit A f x ∧ ∀ r, f ≠ relabel r u ∧ f ≠ relabel r v := by
  obtain ⟨_, _, _, _, _, _, p, q, t, i, j⟩ := minimum_mass ok cr
  exact outside_two p q t i j u v

end Strong.JoinCriterion
