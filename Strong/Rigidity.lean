import Strong.Orbits

/-!
At the three-pattern minimum, which patterns can occur? First separate
one-argument S terms from a particular double constant by subject reduction.
The numerical lower bound in Orbits uses none of this argument.
-/
namespace Strong.JoinCriterion
open Term David

namespace Typing

/-- Interleaving streams makes every type an arrow in a unique way. This
lets us invert a bracket even when an eta return has an arbitrary type. -/
abbrev Ty := Nat → Bool
def arr (a b : Ty) : Ty := fun n => if n % 2 = 0 then a (n/2) else b (n/2)
def dom (t : Ty) : Ty := fun n => t (2*n)
def cod (t : Ty) : Ty := fun n => t (2*n + 1)

theorem left (a b : Ty) : dom (arr a b) = a := by
  funext n
  unfold dom arr
  rw [if_pos (by omega), show 2*n/2 = n by omega]

theorem right (a b : Ty) : cod (arr a b) = b := by
  funext n
  unfold cod arr
  rw [if_neg (by omega), show (2*n+1)/2 = n by omega]

theorem arrow (t : Ty) : arr (dom t) (cod t) = t := by
  funext n
  unfold arr dom cod
  split <;> congr 1 <;> omega

/-- Curry's typing rules, with the arrow fields of the requested type
read off by dom and cod. We require no normalization property of types. -/
def Has (Γ : Nat → Ty) : Term → Ty → Prop
  | var x, t => t = Γ x
  | I, t => dom t = cod t
  | K, t => dom t = cod (cod t)
  | S, t => ∃ b, dom t = arr (dom (cod (cod t))) (arr b (cod (cod (cod t)))) ∧
                   dom (cod t) = arr (dom (cod (cod t))) b
  | f ◇ a, t => ∃ u, Has Γ f (arr u t) ∧ Has Γ a u

variable {Γ : Nat → Ty} {x : Nat} {a b : Term} {s t : Ty}

def assign (Γ : Nat → Ty) (x : Nat) (s : Ty) := fun i => if x = i then s else Γ i

theorem fresh (h : occ x a = false) : Has (assign Γ x s) a t ↔ Has Γ a t := by
  induction a generalizing t with
  | var i => simp [occ] at h; simp only [Has, assign, if_neg h]
  | app a b ia ib =>
    simp only [occ, Bool.or_eq_false_iff] at h
    simp only [Has, ia h.1, ib h.2]
  | _ => rfl

theorem bracket (c : Choice x a b) : Has Γ b (arr s t) ↔ Has (assign Γ x s) a t := by
  induction c generalizing t with
  | i => simp only [Has, left, right, assign, if_true]; exact eq_comm
  | k h =>
    rw [fresh h]
    simp only [Has, left, right, exists_eq_left]
  | eta h =>
    simp only [Has, fresh h, assign, if_true, exists_eq_right]
  | pair _ _ ia ib =>
    simp only [Has, left, right]
    constructor
    · rintro ⟨u, ⟨v, ⟨w, rfl, rfl⟩, l⟩, r⟩
      exact ⟨w, ia.mp l, ib.mp r⟩
    · rintro ⟨w, l, r⟩
      exact ⟨_, ⟨_, ⟨w, rfl, rfl⟩, ia.mpr l⟩, ib.mpr r⟩

/-- No restriction on the result of a split, beyond Choice. -/
theorem preserve {A} (ok : Allowed A) (p : WithBracket A a b) (h : Has Γ a t) :
    Has Γ b t := by
  induction p generalizing Γ t with
  | i =>
    simp only [Has, left, right] at h
    obtain ⟨_, rfl, h⟩ := h
    exact h
  | k =>
    simp only [Has, left, right] at h
    obtain ⟨_, ⟨_, rfl, h⟩, _⟩ := h
    exact h
  | s =>
    simp only [Has, left, right] at h
    obtain ⟨u, ⟨_, ⟨_, ⟨v, rfl, rfl⟩, f⟩, g⟩, a⟩ := h
    exact ⟨v, ⟨u, f, a⟩, ⟨u, g, a⟩⟩
  | merge =>
    simp only [Has, left, right] at h ⊢
    obtain ⟨_, ⟨_, ⟨v, rfl, rfl⟩, ⟨_, rfl, f⟩⟩, ⟨_, rfl, g⟩⟩ := h
    simp only [right] at f g
    exact ⟨_, rfl, v, f, g⟩
  | shrink =>
    simp only [Has, left, right] at h
    obtain ⟨_, ⟨_, ⟨v, rfl, rfl⟩, ⟨_, rfl, f⟩⟩, e⟩ := h
    simp only [left, right] at e
    rw [right, ← e, arrow] at f
    exact f
  | left _ ih => obtain ⟨_, l, r⟩ := h; exact ⟨_, ih l, r⟩
  | right _ ih => obtain ⟨_, l, r⟩ := h; exact ⟨_, l, ih r⟩
  | abs x _ ih =>
    rw [← arrow t] at h ⊢
    exact (bracket (ok x _)).mpr (ih ((bracket (ok x _)).mp h))

/-- Double constants can have a type that no partial S application has.
Typing S p at α → β → γ forces α = β → δ for some δ. Here α is the
all-false stream and β the all-true stream, contradicting the first bit. -/
theorem incompatible {A p} (ok : Allowed A)
    (r : Star (WithBracket A) (K ◇ (K ◇ var 0)) (S ◇ p)) : False := by
  let f : Ty := fun _ => false
  let t : Ty := fun _ => true
  let test (u : Term) := Has (fun _ => f) u (arr f (arr t f))
  have go {u v} (q : Star (WithBracket A) u v) : test u → test v := by
    induction q with
    | refl => exact id
    | cons h _ ih => exact fun e => ih (preserve ok h e)
  have start : test (K ◇ (K ◇ var 0)) := by
    simp only [test, Has, left, right]
    exact ⟨arr t f, rfl, f, (right t f).symm, rfl⟩
  have last := go r start
  simp only [test, Has, left, right] at last
  obtain ⟨_, ⟨_, _, e⟩, _⟩ := last
  cases show false = true from congrFun e 0

end Typing

variable {A : Nat → Term → Term}

/-- A hit either at S or after just one argument. -/
def EarlyS (A : Nat → Term → Term) :=
  (∃ x, Hit A S x) ∨ ∃ p x, Hit A (S ◇ p) x

private theorem partial_path (ok : Allowed A) {a b} (r : Star (WithBracket A) a b)
    (start : ∃ p, a = S ◇ p) : (∃ q, b = S ◇ q) ∨ EarlyS A := by
  have head {u v} (s : WithBracket A u v) (e : u = S) : EarlyS A := by
    cases s <;> try cases e
    next x f _ _ =>
      have c := ok x f
      rw [e] at c
      cases c with | eta h => exact .inl ⟨_, h, e⟩
  induction r with
  | refl => exact .inl start
  | cons h _ ih =>
    obtain ⟨p, e⟩ := start
    cases h <;> try cases e
    · next s _ => exact .inr (head s rfl)
    · exact ih ⟨_, rfl⟩
    · next x f _ _ _ =>
      have c := ok x f
      rw [e] at c
      cases c with | eta h => exact .inr (.inr ⟨_, _, h, e⟩)

/-- Any allowed confluent policy has a success on S or some S p.
A K chain alone cannot supply it. -/
theorem early_S (ok : Allowed A) (cr : Confluent (WithBracket A)) : EarlyS A := by
  obtain ⟨_, l, r⟩ := Minimum.obstruction_fork ok (var 0)
  obtain ⟨_, p, q⟩ := cr l r
  rcases partial_path ok p ⟨_, rfl⟩ with ⟨_, rfl⟩ | hit
  · exact (Typing.incompatible ok q).elim
  · exact hit

/-- Apply the same permutation to the source term and the tested name. -/
def ImageOf (u : Term × Nat) (f : Term) (x : Nat) : Prop :=
  ∃ r, Permutes r ∧ f = relabel r u.1 ∧ x = r u.2

def ThreeCover (A : Nat → Term → Term) : Prop :=
  ∃ u v w, ∀ {f x}, Hit A f x → ImageOf u f x ∨ ImageOf v f x ∨ ImageOf w f x

theorem uniform_cover : ThreeCover uniform := by
  refine ⟨(S, 0), (S ◇ var 0, 1), (S ◇ var 0 ◇ var 1, 2), ?_⟩
  intro f x h
  obtain ⟨r, g, y, p, t, rfl, rfl⟩ := uniform_orbits.mp h
  rcases three_exact.mp t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨_, p, rfl, rfl⟩
  · exact .inr (.inl ⟨_, p, rfl, rfl⟩)
  · exact .inr (.inr ⟨_, p, rfl, rfl⟩)

theorem ThreeCover.chain (cover : ThreeCover A) (ok : Allowed A)
    (cr : Confluent (WithBracket A)) : Chain A := by
  obtain ⟨u, v, w, all⟩ := cover
  rcases chain_or_mass ok cr (max (mass u.1) (max (mass v.1) (mass w.1))) with c | ⟨_, _, h, lt⟩
  · exact c
  rcases all h with ⟨r, _, rfl, _⟩ | ⟨r, _, rfl, _⟩ | ⟨r, _, rfl, _⟩ <;>
    rw [mass_relabel] at lt <;> exfalso <;> omega

/-- Each representative must cover one of the three chain entries. Thus
every renaming invariant shared by the chain holds at all successes. -/
private theorem exhaust (cover : ThreeCover A) {H i j k}
    (a : Hit A H i) (b : Hit A (H ◇ var i) j) (c : Hit A (H ◇ var i ◇ var j) k)
    (P : Term → Bool) (inv : ∀ {r}, Renames r → ∀ f, P (relabel r f) = P f)
    (pa : P H = true) (pb : P (H ◇ var i) = true) (pc : P (H ◇ var i ◇ var j) = true)
    {f x} (hit : Hit A f x) : P f = true := by
  obtain ⟨u, v, w, all⟩ := cover
  have need (s t : Term × Nat) : ∃ g y, Hit A g y ∧ P g = true ∧ ¬ ImageOf s g y ∧ ¬ ImageOf t g y := by
    obtain ⟨g, y, ⟨h, pg⟩, miss⟩ := outside_two (P := fun g y => Hit A g y ∧ P g = true)
      (And.intro a pa) (And.intro b pb) (And.intro c pc)
      (by simp only [mass]; omega) (by simp only [mass]; omega) s.1 t.1
    exact ⟨g, y, h, pg, fun ⟨r, _, e, _⟩ => (miss r).1 e, fun ⟨r, _, e, _⟩ => (miss r).2 e⟩
  have same {s g y} (p : ImageOf s f x) (q : ImageOf s g y) (pg : P g = true) : P f = true := by
    obtain ⟨_, r, rfl, _⟩ := p
    obtain ⟨_, t, rfl, _⟩ := q
    rwa [inv r.1, ← inv t.1]
  rcases all hit with p | p | p
  · obtain ⟨_, _, h, pg, nv, nw⟩ := need v w
    exact same p ((all h).resolve_right (fun q => q.elim nv nw)) pg
  · obtain ⟨_, _, h, pg, nu, nw⟩ := need u w
    exact same p (((all h).resolve_left nu).resolve_right nw) pg
  · obtain ⟨_, _, h, pg, nu, nv⟩ := need u v
    exact same p (((all h).resolve_left nu).resolve_left nv) pg

private def headK : Term → Bool
  | K => true
  | a ◇ _ => headK a
  | _ => false

/-- A cover by three patterns forces an S chain even without symmetry. -/
theorem forced_S (ok : Allowed A) (cr : Confluent (WithBracket A)) (cover : ThreeCover A) :
    ∃ i j k, Hit A S i ∧ Hit A (S ◇ var i) j ∧ Hit A (S ◇ var i ◇ var j) k := by
  obtain ⟨_, i, j, k, rfl | rfl, a, b, c⟩ := cover.chain ok cr
  · exact ⟨_, _, _, a, b, c⟩
  have inv {r : Nat → Nat} (_ : Renames r) (t) : headK (relabel r t) = headK t := by
    unfold relabel
    induction t with
    | app _ _ ih _ => exact ih
    | _ => rfl
  rcases early_S ok cr with ⟨_, h⟩ | ⟨_, _, h⟩ <;>
    cases exhaust cover a b c headK inv rfl rfl rfl h

/-- Even without symmetry every success has one of the three S forms. -/
theorem only_S (ok : Allowed A) (cr : Confluent (WithBracket A)) (cover : ThreeCover A)
    {f x} (h : Hit A f x) : Hit uniform f x := by
  obtain ⟨i, j, k, a, b, c⟩ := forced_S ok cr cover
  have ji := b.1
  simp [occ] at ji
  exact uniform_exact.mpr ⟨h.1, prefixS_iff.mp
    (exhaust cover a b c prefixS prefix_relabel rfl rfl (by simp [prefixS, Ne.symm ji]) h)⟩

/-- For symmetric optimal policies the successful inputs are unique.
No equality of policies on unsuccessful inputs is asserted. -/
theorem optimal_hits (ok : Allowed A) (cr : Confluent (WithBracket A)) (sym : Symmetric A)
    (cover : ThreeCover A) {f x} : Hit A f x ↔ Hit uniform f x := by
  obtain ⟨_, _, _, a, b, c⟩ := forced_S ok cr cover
  exact ⟨only_S ok cr cover, sym.fill a b c⟩

end Strong.JoinCriterion
