import Strong.OneName

/-!
Add just one expansion, S to its marked encoding, to David's contextual
system. Every strong step can then be followed in the forward direction.
The intermediate proof does not use either confluence theorem.
-/
namespace Strong.JoinCriterion
open Term David

/-- A finite derivation with one extra rule. The plain bracket lifts the
extra rule too, which is important in nested abstractions. -/
inductive Reach : Term → Term → Prop where
  | refl {a} : Reach a a
  | aux {a b} : Aux true a b → Reach a b
  | expand : Reach S sMark
  | app {a b c d} : Reach a b → Reach c d → Reach (a ◇ c) (b ◇ d)
  | lift (x : Nat) {a b} : Reach a b → Reach (block x a) (block x b)
  | trans {a b c} : Reach a b → Reach b c → Reach a c

namespace Reach

theorem many {a b} (h : Star (Aux true) a b) : Reach a b := by
  induction h with
  | refl => exact .refl
  | cons g _ ih => exact .trans (.aux g) ih

theorem clean (x : Nat) (a : Term) : Reach (block x a) (br x a) :=
  many (block_to_br x a)

theorem apply_br (x : Nat) (t : Term) : Reach (br x t ◇ var x) t := by
  have general : ∀ {a u}, Choice x a u → Reach (u ◇ var x) a := by
    intro a u h
    induction h with
    | i => exact .aux .i
    | k => exact .aux .k
    | eta => exact .refl
    | pair _ _ p q => exact .trans (.aux .s) (.app p q)
  exact general (Choice.canonical x t)

theorem close_S (x : Nat) {a b : Term} (ha : occ x a = false) (hb : occ x b = false) :
    br x (sBody a b x) = S ◇ a ◇ b := by
  have t : occ x (a ◇ var x) = true := by simp [occ]
  unfold sBody
  rw [br, if_neg (by simp [t]), if_neg (by simp [t]), br_eta ha, br_eta hb]

/-- After one argument the two remaining holes can be given fresh names. -/
theorem first {a : Term} {x z : Nat} (ax : occ x a = false)
    (az : occ z a = false) (xz : x ≠ z) :
    Reach (S ◇ a) (block x (block z (sBody a (var x) z))) := by
  refine .trans (.app .expand .refl) ?_
  rw [← s_first ax az xz]
  exact many (block_apply 0 _ a)

/-- Open the S mark twice with the intended hole x last. -/
theorem second {a b : Term} {x : Nat} (ax : occ x a = false) (bx : occ x b = false) :
    Reach (S ◇ a ◇ b) (block x (sBody a b x)) := by
  let y := max (bound a) x + 1
  have ay : occ y a = false := occ_bound (by unfold y; omega)
  have yx : y ≠ x := by unfold y; omega
  refine .trans (.app (first ay ax yx) .refl) ?_
  rw [← s_second ay ax bx yx]
  exact many (block_apply y _ b)

/-- Two partial applications can occur when cancelling a fresh argument.
Both can be expanded to the plain bracket of their application. -/
theorem partialS {x a} (ax : occ x a = false) :
    Reach (S ◇ a) (block x (S ◇ a ◇ var x)) := by
  let z := max (bound a) x + 1
  have az : occ z a = false := occ_bound (by unfold z; omega)
  have xz : x ≠ z := by unfold z; omega
  refine .trans (first ax az xz) (.lift x ?_)
  have e : occ z (var x) = false := distinctAtoms (Ne.symm xz)
  rw [← close_S z az e]
  exact clean z _

theorem bare (x : Nat) : Reach S (block x (S ◇ var x)) := by
  rw [block_eta (a := S) rfl]
  -- Expose the two inner brackets of the mark before shrinking them.
  have u := clean 2 (sBody (var 0) (var 1) 2)
  rw [close_S 2 rfl rfl] at u
  exact .trans .expand (.lift 0 (.trans (.lift 1 u) (.aux (.shrink rfl))))

/-- At a split we use the expanded S on the two canonical children.
They can be applied to the original variable to recover the body. -/
theorem split (x : Nat) (a b : Term) :
    Reach (S ◇ br x a ◇ br x b) (block x (a ◇ b)) :=
  .trans (second (Minari.occ_br x a) (Minari.occ_br x b))
    (.lift x (.app (apply_br x a) (apply_br x b)))

end Reach

/-- The induction needs arbitrary paths only at these three prefixes of S.
The first two clauses for S cancel a last variable. The third handles a split.
No general cancellation principle for P is required. -/
structure Lifting (P : Term → Term → Prop) : Prop where
  refl : ∀ {a}, P a a
  i : ∀ {a}, P (I ◇ a) a
  k : ∀ {a b}, P (K ◇ a ◇ b) a
  s : ∀ {a b c}, P (S ◇ a ◇ b ◇ c) (a ◇ c ◇ (b ◇ c))
  app : ∀ {a b c d}, P a b → P c d → P (a ◇ c) (b ◇ d)
  bare : ∀ {x v}, P (S ◇ var x) v → P S (br x v)
  partialS : ∀ {x a v}, occ x a = false → P (S ◇ a ◇ var x) v → P (S ◇ a) (br x v)
  split : ∀ (x) {a b v}, P (a ◇ b) v → P (S ◇ br x a ◇ br x b) (br x v)

/-- Retain the shape of a step for the next abstraction. Only the three
unsaturated S prefixes need a general path without a structural witness. -/
inductive Frame (P : Term → Term → Prop) : Term → Term → Prop where
  | refl {a} : Frame P a a
  | i {a} : Frame P (I ◇ a) a
  | k {a b} : Frame P (K ◇ a ◇ b) a
  | s {a b c} : Frame P (S ◇ a ◇ b ◇ c) (a ◇ c ◇ (b ◇ c))
  | left {a b c} : Frame P a b → (∀ x, occ x a = false → occ x b = false) →
      Frame P (a ◇ c) (b ◇ c)
  | right {a b c} : Frame P b c → Frame P (a ◇ b) (a ◇ c)
  | bare {t} : P S t → Frame P S t
  | partialS {a t} : P (S ◇ a) t → Frame P (S ◇ a) t
  | split {a b t} : P (S ◇ a ◇ b) t → Frame P (S ◇ a ◇ b) t

namespace Frame
variable {P : Term → Term → Prop} (L : Lifting P)
include L

theorem path {a b} (h : Frame P a b) : P a b := by
  induction h with
  | refl => exact L.refl
  | i => exact L.i
  | k => exact L.k
  | s => exact L.s
  | left _ _ ih => exact L.app ih L.refl
  | right _ ih => exact L.app L.refl ih
  | bare p | partialS p | split p => exact p

theorem cancel {x f v} (hx : occ x f = false) (h : Frame P (f ◇ var x) v) :
    Frame P f (br x v) := by
  cases h with
  | refl => rw [br_eta hx]; exact .refl
  | i => simp only [br, ↓reduceIte]; exact .refl
  | k => simp only [occ, Bool.false_or] at hx; rw [br_fresh hx]; exact .refl
  | @s a b =>
    simp only [occ, Bool.false_or, Bool.or_eq_false_iff] at hx
    rw [show br x (a ◇ var x ◇ (b ◇ var x)) = S ◇ a ◇ b from Reach.close_S x hx.1 hx.2]
    exact .refl
  | left p fresh => rw [br_eta (fresh x hx)]; exact p
  | right p => cases p; rw [br_eta hx]; exact .refl
  | partialS p =>
    exact .bare (L.bare p)
  | split p =>
    simp only [occ, Bool.false_or] at hx
    exact .partialS (L.partialS hx p)

theorem abstract_step {a b} (x : Nat) (h : Frame P a b)
    (fresh : occ x a = false → occ x b = false) : Frame P (br x a) (br x b) := by
  by_cases e : occ x a = false
  · rw [br_fresh e, br_fresh (fresh e)]
    exact .right h
  cases a with
  | var i => cases h; exact .refl
  | app p q =>
    rw [br, if_neg (by simpa only [occ, Bool.or_eq_false_iff] using e)]
    split
    · next g => rw [g.2] at h; exact cancel L g.1 h
    · exact .split (L.split x (h.path L))
  | _ => exact (e rfl).elim

theorem from_step {a b} (h : Step a b) : Frame P a b := by
  have noNew {u v} (g : Step u v) (x : Nat) (e : occ x u = false) : occ x v = false := by
    cases hv : occ x v with
    | false => rfl
    | true => exact Bool.false_ne_true (e.symm.trans (survives g hv)) |>.elim
  induction h with
  | i => exact .i
  | k => exact .k
  | s => exact .s
  | left h ih => exact .left ih (noNew h)
  | right _ ih => exact .right ih
  | abs x h ih => exact abstract_step L x ih (noNew h x)

end Frame

theorem Lifting.simulate {P : Term → Term → Prop} (L : Lifting P) {a b} (h : Step a b) :
    P a b := (Frame.from_step L h).path L

theorem Reach.lifting : Lifting Reach where
  refl := .refl
  i := .aux .i
  k := .aux .k
  s := .aux .s
  app := .app
  bare := fun {x v} p => .trans (Reach.bare x) (.trans (.lift x p) (Reach.clean x v))
  partialS := fun {x _a v} hx p =>
    .trans (Reach.partialS hx) (.trans (.lift x p) (Reach.clean x v))
  split := fun x {a b v} p =>
    .trans (Reach.split x a b) (.trans (.lift x p) (Reach.clean x v))

theorem expand_simulation {a b} (h : Step a b) : Reach a b :=
  Reach.lifting.simulate h

end Strong.JoinCriterion
