import Strong.ThreeTests

/-!
Fewer than three successful source terms cannot suffice, even if the policy
can make arbitrary permitted choices below the root of an application.
-/
namespace Strong.JoinCriterion
open Term

/-- A chain of successful brackets at a constant and its two initial applications. -/
def Chain (A : Nat → Term → Term) : Prop :=
  ∃ H x y z, (H = S ∨ H = K) ∧ Hit A H x ∧ Hit A (H ◇ var x) y ∧
    Hit A (H ◇ var x ◇ var y) z

/-- The three witnesses have pairwise distinct terms and pairwise distinct names. -/
def HasThree (A : Nat → Term → Term) : Prop :=
  ∃ f g h x y z, Hit A f x ∧ Hit A g y ∧ Hit A h z ∧
    (f ≠ g ∧ f ≠ h ∧ g ≠ h) ∧ (x ≠ y ∧ x ≠ z ∧ y ≠ z)

variable {A : Nat → Term → Term}

theorem Chain.three (h : Chain A) : HasThree A := by
  obtain ⟨H, x, y, z, c, a, b, d⟩ := h
  have u := b.1
  have v := d.1
  simp only [occ, Bool.or_eq_false_iff] at u v
  have fresh {i j} (e : (i == j) = false) : j ≠ (i : Nat) := by
    rintro rfl; simp at e
  refine ⟨_, _, _, _, _, _, a, b, d, ⟨?_, ?_, ?_⟩, fresh u.2, fresh v.1.2, fresh v.2⟩ <;>
    rcases c with rfl | rfl <;> intro e <;> cases e

namespace Minimum

/-- A tree made entirely of variables cannot step, even under a bracket. -/
inductive Variables : Term → Prop where
  | atom {x} : Variables (var x)
  | app {a b} : Variables a → Variables b → Variables (a ◇ b)

theorem Variables.body {a u x} (p : Choice x a u) (v : Variables u) : Variables a := by
  cases p with
  | i => cases v
  | k => cases v with | app l _ => cases l
  | eta => exact .app v .atom
  | pair => cases v with | app l _ => cases l with | app l _ => cases l

theorem Variables.parts {a b} (h : Variables (a ◇ b)) : Variables a ∧ Variables b := by
  cases h with | app p q => exact ⟨p,q⟩

theorem Variables.inert (ok : Allowed A) {a b} (h : WithBracket A a b) :
    Variables a → False := by
  induction h with
  | i => intro p; cases p.parts.1
  | k | shrink | merge => intro p; cases p.parts.1.parts.1
  | s => intro p; cases p.parts.1.parts.1.parts.1
  | left _ ih => exact fun p => ih p.parts.1
  | right _ ih => exact fun p => ih p.parts.2
  | abs x _ ih => exact fun v => ih (v.body (ok x _))

/-- Follow a constant only along prefixes where the preceding test succeeded. -/
inductive Guard (A : Nat → Term → Term) : Term → Prop where
  | base {H} : H = S ∨ H = K → Guard A H
  | one {H x} : H = S ∨ H = K → Hit A H x → Guard A (H ◇ var x)
  | two {H x y} : H = S ∨ H = K → Hit A H x → Hit A (H ◇ var x) y →
      Guard A (H ◇ var x ◇ var y)

theorem Guard.extend {f x} (g : Guard A f) (e : Hit A f x) :
    Guard A (f ◇ var x) ∨ Chain A := by
  cases g with
  | base h => exact .inl (.one h e)
  | one h a => exact .inl (.two h a e)
  | two h a b => exact .inr ⟨_, _, _, _, h, a, b, e⟩

theorem Guard.parts {a b} (g : Guard A (a ◇ b)) :
    Guard A a ∧ Variables b ∧ ∀ x y, a ≠ K ◇ var x ◇ var y := by
  cases g with
  | base h => rcases h with h | h <;> cases h
  | one h _ => exact ⟨.base h, .atom, by rcases h with rfl | rfl <;> intros _ _ e <;> cases e⟩
  | two h p _ => exact ⟨.one h p, .atom, by rcases h with rfl | rfl <;> intros _ _ e <;> cases e⟩

/-- For a guarded output all alternatives to eta have a variable-only body. -/
theorem Guard.body {a f x} (g : Guard A f) (c : Choice x a f) :
    Variables a ∨ (a = f ◇ var x ∧ occ x f = false) := by
  cases c with
  | i => cases g with | base h => rcases h with e | e <;> cases e
  | k => exact .inl g.parts.2.1
  | eta e => exact .inr ⟨rfl, e⟩
  | pair p q => exact .inl (.app (g.parts.1.parts.2.1.body p) (g.parts.2.1.body q))

/-- K x y can contract. Closing that contraction at y gives K x again. -/
def Unchanged (a b : Term) : Prop :=
  a = b ∨ ∃ x y, a = K ◇ var x ◇ var y ∧ b = var x

theorem close_K (ok : Allowed A) {f x v} (hit : Hit A f x)
    (u : Unchanged (f ◇ var x) v) : A x (f ◇ var x) = A x v := by
  rcases u with rfl | ⟨i, j, e, rfl⟩
  · rfl
  cases e
  rw [hit.2]
  have c := ok x (var i)
  generalize A x (var i) = t at c ⊢
  cases c with
  | k => rfl
  | i => have e := hit.1; simp [occ] at e

theorem guard_step (ok : Allowed A) {a b} (h : WithBracket A a b) :
    Guard A a → Unchanged a b ∨ Chain A := by
  induction h with
  | i => intro g; have e := g.parts.1; cases e with | base d => rcases d with d | d <;> cases d
  | k =>
    intro g
    cases g with
    | base d => rcases d with d | d <;> cases d
    | one d _ => rcases d with d | d <;> cases d
    | two => exact .inl (.inr ⟨_, _, rfl, rfl⟩)
  | s =>
    intro g
    cases g with
    | base d | one d _ | two d _ _ => rcases d with d | d <;> cases d
  | shrink => intro g; cases g.parts.2.1
  | merge => intro g; cases g.parts.2.1 with | app e _ => cases e
  | left _ ih =>
    intro g
    obtain ⟨p, _, no⟩ := g.parts
    rcases ih p with (e | ⟨i, j, e, _⟩) | done
    · exact .inl (.inl (by rw [e]))
    · exact (no i j e).elim
    · exact .inr done
  | right h _ => exact fun g => (Variables.inert ok h g.parts.2.1).elim
  | @abs x u v h ih =>
    intro g
    rcases g.body (ok x u) with w | ⟨e, f⟩
    · exact (Variables.inert ok h w).elim
    have hit : Hit A (A x u) x := ⟨f, congrArg (A x) e.symm⟩
    rcases g.extend hit with p | done
    · rw [← e] at p
      rcases ih p with q | done
      · rw [e] at q
        exact .inl (.inl (hit.2.symm.trans (close_K ok hit q)))
      · exact .inr done
    · exact .inr done

/-- A payload y can be any application tree of variables. The first
endpoint S (K (K y)) has only one argument on S, excluding a split. -/
inductive Slice (y : Term) : Term → Prop where
  | s : Slice y S
  | k : Slice y K
  | tree {t} : Variables t → Slice y t
  | ky : Slice y (K ◇ y)
  | kky : Slice y (K ◇ (K ◇ y))
  | skky : Slice y (S ◇ (K ◇ (K ◇ y)))

theorem Slice.parts {y a b} (vy : Variables y) (h : Slice y (a ◇ b)) :
    Slice y a ∧ Slice y b := by
  cases h with
  | tree t => exact ⟨.tree t.parts.1, .tree t.parts.2⟩
  | ky => exact ⟨.k, .tree vy⟩
  | kky => exact ⟨.k, .ky⟩
  | skky => exact ⟨.s, .kky⟩

def TestAt (A : Nat → Term → Term) (y : Term) : Prop :=
  ∃ f x, Hit A f x ∧
    (f = K ◇ y ∨ f = K ◇ (K ◇ y) ∨ f = S ◇ (K ◇ (K ◇ y)))

theorem slice_step (ok : Allowed A) {a b y} (vy : Variables y) (h : WithBracket A a b) :
    Slice y a → a = b ∨ Chain A ∨ TestAt A y := by
  induction h with
  | i => intro p; cases p with | tree t => cases t.parts.1
  | k | merge | shrink => intro p; cases p with | tree t => cases t.parts.1.parts.1
  | s => intro p; cases p with | tree t => cases t.parts.1.parts.1.parts.1
  | left _ ih =>
    intro p
    rcases ih (p.parts vy).1 with e | d
    · exact .inl (by rw [e])
    · exact .inr d
  | right _ ih =>
    intro p
    rcases ih (p.parts vy).2 with e | d
    · exact .inl (by rw [e])
    · exact .inr d
  | @abs x u v h ih =>
    intro p
    have base (c : A x u = S ∨ A x u = K) :
        A x u = A x v ∨ Chain A ∨ TestAt A y := by
      rcases guard_step ok (.abs x h) (.base c) with (e | ⟨j, k, e, _⟩) | done
      · exact .inl e
      · rw [e] at c
        rcases c with d | d <;> cases d
      · exact .inr (.inl done)
    have choice := ok x u
    generalize eq : A x u = w at choice p base ⊢
    cases choice with
    | i => cases p with | tree t => cases t
    | pair => cases p with | tree t => cases t.parts.1.parts.1
    | k =>
      rcases ih (p.parts vy).2 with e | done
      · exact .inl (eq.symm.trans (congrArg (A x) e))
      · exact .inr done
    | eta e =>
      have hit : Hit A _ x := ⟨e, eq⟩
      cases p with
      | s => exact base (.inl rfl)
      | k => exact base (.inr rfl)
      | tree t => exact (Variables.inert ok h (.app t .atom)).elim
      | ky => exact .inr (.inr ⟨_, _, hit, .inl rfl⟩)
      | kky => exact .inr (.inr ⟨_, _, hit, .inr (.inl rfl)⟩)
      | skky => exact .inr (.inr ⟨_, _, hit, .inr (.inr rfl)⟩)

theorem slice_path (ok : Allowed A) {a b y} (vy : Variables y)
    (h : Star (WithBracket A) a b) : Slice y a → a = b ∨ Chain A ∨ TestAt A y := by
  induction h with
  | refl => exact fun _ => .inl rfl
  | cons p _ ih =>
    intro term
    rcases slice_step ok vy p term with rfl | done
    · exact ih term
    · exact .inr done

/-- Two fresh arguments expose the constant y. -/
theorem obstruction (y : Term) : Red (S ◇ (K ◇ (K ◇ y))) (K ◇ (K ◇ y)) := by
  let x := bound y
  let z := x + 1
  have xy : occ x y = false := occ_bound (Nat.le_refl _)
  have zy : occ z y = false := occ_bound (Nat.le_succ _)
  have zx : occ z (var x) = false := distinctAtoms (Nat.succ_ne_self _)
  have fresh : occ z (S ◇ (K ◇ (K ◇ y)) ◇ var x) = false := by
    change (occ z y || occ z (var x)) = false
    rw [zy, zx]; rfl
  have h : Red (S ◇ (K ◇ (K ◇ y)) ◇ var x ◇ var z) y :=
    .cons .s (.cons (.left .k) (.single .k))
  have p := Red.abs z h
  rw [br_eta fresh, br_fresh zy] at p
  have q := Red.abs x p
  rw [br_eta (a := S ◇ (K ◇ (K ◇ y))) xy, br_fresh (t := K ◇ y) xy] at q
  exact q

/-- The payload contains every name through n. -/
def listVars : Nat → Term
  | 0 => var 0
  | i+1 => listVars i ◇ var (i+1)

theorem listVars_tree (n : Nat) : Variables (listVars n) := by
  induction n with
  | zero => exact .atom
  | succ _ ih => exact .app ih .atom

theorem listVars_large {n x : Nat} (e : occ x (listVars n) = false) : n < x := by
  induction n with
  | zero => simp [listVars, occ] at e; omega
  | succ n ih =>
    simp [listVars, occ] at e
    have := ih e.1
    omega

theorem listVars_bound (n : Nat) : n < bound (listVars n) := by
  cases n with
  | zero => exact Nat.zero_lt_succ _
  | succ => rw [listVars, bound, bound]; omega

end Minimum

open Minimum

/-- Every payload forces a successful term among three explicit choices
unless a constant already has a chain. No confluence of Step is used. -/
theorem chain_or_test (ok : Allowed A) (cr : Confluent (WithBracket A))
    {y} (vy : Variables y) : Chain A ∨ TestAt A y := by
  have eq := (equations ok).mpr (.many (obstruction y))
  obtain ⟨_, p, q⟩ := eq_meet cr eq
  rcases slice_path ok vy p .skky with u | d
  · rcases slice_path ok vy q .kky with v | d
    · have bad := u.trans v.symm
      cases bad
    · exact d
  · exact d

/-- With either a bounded set of successful terms or a bounded set of
test names the constant chain is forced. -/
theorem chain_or_large (ok : Allowed A) (cr : Confluent (WithBracket A)) (n : Nat) :
    Chain A ∨ ∃ f x, Hit A f x ∧ n < bound f ∧ n < x := by
  rcases chain_or_test ok cr (listVars_tree n) with c | ⟨f, x, hit, pos⟩
  · exact .inl c
  refine .inr ⟨f, x, hit, ?_, ?_⟩
  · have h := listVars_bound n
    rcases pos with rfl | rfl | rfl <;> simpa [bound] using h
  · apply listVars_large
    have h := hit.1
    rcases pos with rfl | rfl | rfl <;> simpa [occ] using h

theorem bounded_chain (ok : Allowed A) (cr : Confluent (WithBracket A))
    (n : Nat) (small : ∀ f x, Hit A f x → bound f ≤ n ∨ x ≤ n) : Chain A := by
  rcases chain_or_large ok cr n with chain | ⟨f, x, hit, a, b⟩
  · exact chain
  · exact ((small f x hit).elim (Nat.not_le_of_gt a) (Nat.not_le_of_gt b)).elim

/-- At least three successful pairs, with both coordinates pairwise distinct. -/
theorem minimum_three (ok : Allowed A) (cr : Confluent (WithBracket A)) : HasThree A := by
  rcases chain_or_large ok cr 0 with c | ⟨a, x, p, _, _⟩
  · exact c.three
  rcases chain_or_large ok cr (max (bound a) x) with c | ⟨b, y, q, m, i⟩
  · exact c.three
  rcases chain_or_large ok cr (max (bound b) y) with c | ⟨d, z, r, n, j⟩
  · exact c.three
  refine ⟨_, _, _, _, _, _, p, q, r, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rintro rfl <;> omega

end Strong.JoinCriterion
