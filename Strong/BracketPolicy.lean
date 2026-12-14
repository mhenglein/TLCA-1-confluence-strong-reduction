import Strong.JoinCriterion

/-!
Vary only the bracket in the contextual version of David's Definition 10.
Every fixed choice gives the same equations. An outer eta test suffices for
directed confluence. David's unmodified bracket fails the fresh-variable test.
-/
namespace Strong.JoinCriterion
open Term

/-- The failure is already visible after a single fresh argument.
S (K I) y and y have no auxiliary join, although their applications do. -/
theorem failed_test : ¬ FreshTest (David.Aux true) := by
  intro test
  have r : Star (David.Aux true) (David.Peak.other ◇ var 1) (var 0 ◇ var 1) :=
    .cons .s (.cons (.left .k) (.single .i))
  obtain ⟨d, p, q⟩ := test (x := 1) (a := David.Peak.other) (b := var 0) rfl rfl
    ⟨_, r, .refl⟩
  have e : David.Peak.other = d := David.Peak.fixed (David.Peak.normal_right 0) p
  have f : var 0 = d := David.Peak.fixed (David.Peak.normal_var 0) q
  cases e.trans f.symm

/-- Definition 10 with only the bracket in rule 4 left as a parameter. -/
inductive WithBracket (B : Nat → Term → Term) : Term → Term → Prop where
  | i {a} : WithBracket B (I ◇ a) a
  | k {a b} : WithBracket B (K ◇ a ◇ b) a
  | s {a b c} : WithBracket B (S ◇ a ◇ b ◇ c) (a ◇ c ◇ (b ◇ c))
  | merge {a b} : WithBracket B (S ◇ (K ◇ a) ◇ (K ◇ b)) (K ◇ (a ◇ b))
  | shrink {a} : WithBracket B (S ◇ (K ◇ a) ◇ I) a
  | left {a a' b} : WithBracket B a a' → WithBracket B (a ◇ b) (a' ◇ b)
  | right {a b b'} : WithBracket B b b' → WithBracket B (a ◇ b) (a ◇ b')
  | abs (x : Nat) {a b} : WithBracket B a b → WithBracket B (B x a) (B x b)

theorem original {a b} : WithBracket David.block a b ↔ David.Aux true a b := by
  constructor
  · intro h
    induction h with
    | i => exact .i
    | k => exact .k
    | s => exact .s
    | merge => exact .merge
    | shrink => exact .shrink rfl
    | left _ ih => exact .left ih
    | right _ ih => exact .right ih
    | abs x _ ih => exact .abs x ih
  · intro h
    induction h with
    | i => exact .i
    | k => exact .k
    | s => exact .s
    | merge => exact .merge
    | shrink _ => exact .shrink
    | left _ ih => exact .left ih
    | right _ ih => exact .right ih
    | abs x _ ih => exact .abs x ih

variable {B : Nat → Term → Term}

/-- Application of policy paths needs only the two context rules. -/
theorem WithBracket.app {u v w z} (p : Star (WithBracket B) u v) (q : Star (WithBracket B) w z) :
    Star (WithBracket B) (u ◇ w) (v ◇ z) :=
  (Star.lift (· ◇ w) WithBracket.left p).trans (Star.lift (v ◇ ·) WithBracket.right q)

theorem basis (B : Nat → Term → Term) : Basis (WithBracket B) where
  head := by
    intro u v h
    induction h with
    | i => exact .single .i
    | k => exact .single .k
    | s => exact .single .s
    | app _ ih => exact Star.lift (· ◇ _) WithBracket.left ih
  app := WithBracket.app

/-- Derive failure from the equations and the single failed fresh test. -/
theorem fails_by_criterion : ¬ Confluent (David.Aux true) :=
  fun cr => failed_test (test_of_same cr David.same_equations.symm)

/-- Every chosen bracket can also be optimized by the parameterized
system itself, using only application, merge and shrink. -/
theorem optimize {x a u} (p : Choice x a u) :
    Star (WithBracket B) u (br x a) := by
  induction p with
  | i => simp [br]; exact .refl
  | k fresh => rw [br_fresh fresh]; exact .refl
  | eta fresh => rw [br_eta fresh]; exact .refl
  | @pair a b u v _ _ ih ig =>
    refine (WithBracket.app (WithBracket.app (.refl (a := S)) ih) ig).trans ?_
    rw [br]
    split
    · next h => rw [br_fresh h.1, br_fresh h.2]; exact .single .merge
    · split
      · next h =>
        rw [br_fresh h.1, h.2]
        have e : br x (var x) = I := by simp [br]
        rw [e]; exact .single .shrink
      · exact .refl

abbrev Allowed (B : Nat → Term → Term) := ∀ x a, Choice x a (B x a)

theorem sound (ok : Allowed B) {u v} (h : WithBracket B u v) : Joinable u v := by
  induction h with
  | i => exact .ofRed (.single .i)
  | k => exact .ofRed (.single .k)
  | s => exact .ofRed (.single .s)
  | merge => exact .ofRed (Red.merge ..)
  | shrink => exact .ofRed (Red.eta _)
  | left _ ih => exact ih.app (.ofRed .refl)
  | right _ ih => exact Joinable.app (.ofRed .refl) ih
  | abs x _ ih => exact .lift (ok x _) (ok x _) ih

theorem into_policy (ok : Allowed B) {a b} (h : Step a b) :
    Converts (WithBracket B) a b := by
  induction h with
  | i => exact .step .i
  | k => exact .step .k
  | s => exact .step .s
  | left _ ih => exact Converts.bind (· ◇ _) (fun h => .step (.left h)) ih
  | right _ ih => exact Converts.bind (_ ◇ ·) (fun h => .step (.right h)) ih
  | abs x _ ih =>
    exact .trans (.rev (.many (optimize (ok x _))))
      (.trans (Converts.bind (B x) (fun h => .step (.abs x h)) ih) (.many (optimize (ok x _))))

/-- Generalizes David's Theorem 12. No confluence premise or eta condition. -/
theorem equations (ok : Allowed B) {a b} :
    Converts (WithBracket B) a b ↔ Converts Step a b := by
  constructor
  · exact Converts.bind id (fun h => (sound ok h).converts)
  · exact Converts.bind id (into_policy ok)

theorem policy_criterion (ok : Allowed B) :
    Confluent (WithBracket B) ↔ FreshTest (WithBracket B) :=
  same_theory (basis B) (equations ok)

/-- It is enough to honor eta at the root of the input to each bracket.
Choices below that root need not follow the optimized algorithm. -/
theorem policy (ok : Allowed B)
    (eta : ∀ {x f}, occ x f = false → B x (f ◇ var x) = f) :
    Confluent (WithBracket B) ∧ ∀ {u v}, Converts (WithBracket B) u v ↔ Converts Step u v := by
  refine ⟨(policy_criterion ok).mpr ?_, equations ok⟩
  intro x u v hu hv h
  obtain ⟨w, p, q⟩ := h
  refine ⟨B x w, ?_, ?_⟩
  · simpa only [eta hu] using Star.lift (B x) (WithBracket.abs x) p
  · simpa only [eta hv] using Star.lift (B x) (WithBracket.abs x) q

/-- Test the eta clause once. On failure, use David's unmodified block
on the entire term, with no recursive eta optimization. -/
def outer (x : Nat) : Term → Term
  | .app f a => if occ x f = false ∧ a = var x then f else David.block x (f ◇ a)
  | t => David.block x t

theorem outer_ok (x : Nat) (t : Term) : Choice x t (outer x t) := by
  cases t with
  | app f a =>
    rw [outer]; split
    · next e => rw [e.2]; exact .eta e.1
    · exact .plain _ _
  | _ => exact .plain _ _

theorem outer_eta {x f} (h : occ x f = false) : outer x (f ◇ var x) = f := by
  rw [outer, if_pos ⟨h, rfl⟩]

theorem outer_repair :
    Confluent (WithBracket outer) ∧
    ∀ {u v}, Converts (WithBracket outer) u v ↔ Converts Step u v :=
  policy outer_ok outer_eta

/-- This bracket differs from both algorithms on the relevant inputs. -/
theorem distinct :
    outer 1 (I ◇ (var 0 ◇ var 1)) ≠ br 1 (I ◇ (var 0 ◇ var 1)) ∧
    outer 1 (var 0 ◇ var 1) ≠ David.block 1 (var 0 ◇ var 1) := by
  constructor <;> intro h <;> cases h

theorem repaired_example : Star (WithBracket outer) David.Peak.other (var 0) := by
  have p : Star (WithBracket outer) (David.Peak.other ◇ var 1) (var 0 ◇ var 1) :=
    .cons .s (.cons (.left .k) (.single .i))
  exact Star.lift (outer 1) (WithBracket.abs 1) p

end Strong.JoinCriterion
