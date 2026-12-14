import Strong.Expansion

/-!
An allowed fixed bracket that agrees with David's plain algorithm except
on three individual inputs. Those inputs expand S in one lifted step.
-/
namespace Strong.JoinCriterion
open Term David

/-- A success counts only an exact root return at a fresh variable. -/
def Hit (A : Nat → Term → Term) (f : Term) (x : Nat) : Prop :=
  occ x f = false ∧ A x (f ◇ var x) = f

/-- Arbitrarily large names on which the bracket always uses the plain algorithm. -/
def PlainNames (A : Nat → Term → Term) : Prop :=
  ∀ n, ∃ z, n ≤ z ∧ ∀ t, A z t = block z t

variable {A : Nat → Term → Term}

private theorem lift_plain (names : PlainNames A) {u v : Term}
    (path : ∀ σ, Star (WithBracket A) (inst σ u) (inst σ v)) (x : Nat) (σ : Nat → Term) :
    Star (WithBracket A) (inst σ (block x u)) (inst σ (block x v)) := by
  obtain ⟨z, h, plain⟩ :=
    names (max (bound (inst σ (block x u))) (bound (inst σ (block x v))))
  have hu : occ z (inst σ (block x u)) = false :=
    occ_bound (Nat.le_trans (Nat.le_max_left _ _) h)
  have hv : occ z (inst σ (block x v)) = false :=
    occ_bound (Nat.le_trans (Nat.le_max_right _ _) h)
  rw [← block_inst hu, ← block_inst hv, ← plain, ← plain]
  exact Star.lift (A z) (WithBracket.abs z) (path (protect σ x z))

theorem plain_aux (names : PlainNames A) {u v} (h : Aux true u v) (σ : Nat → Term) :
    Star (WithBracket A) (inst σ u) (inst σ v) := by
  induction h generalizing σ with
  | i => exact .single .i
  | k => exact .single .k
  | s => exact .single .s
  | merge => exact .single .merge
  | shrink => exact .single .shrink
  | left _ ih => exact WithBracket.app (ih σ) .refl
  | right _ ih => exact WithBracket.app .refl (ih σ)
  | abs x _ ih => exact lift_plain names ih x σ

theorem implement (names : PlainNames A) (grow : Star (WithBracket A) S sMark)
    {u v} (h : Reach u v) (σ : Nat → Term) :
    Star (WithBracket A) (inst σ u) (inst σ v) := by
  induction h generalizing σ with
  | refl => exact .refl
  | aux h => exact plain_aux names h σ
  | expand => exact grow
  | app _ _ i j => exact WithBracket.app (i σ) (j σ)
  | lift x _ i => exact lift_plain names i x σ
  | trans _ _ i j => exact (i σ).trans (j σ)

theorem expansion_simulates (names : PlainNames A) (grow : Star (WithBracket A) S sMark)
    {u v} (h : Step u v) : Star (WithBracket A) u v := by
  simpa only [inst_id] using implement names grow (expand_simulation h) var

theorem expansion_confluence (ok : Allowed A) (names : PlainNames A)
    (grow : Star (WithBracket A) S sMark) : Confluent (WithBracket A) := by
  intro t a b p q
  obtain ⟨_, r, s⟩ := common_reduct David.confluence (sound ok) (sound ok) p q
  exact ⟨_, Star.bind id (expansion_simulates names grow) r,
    Star.bind id (expansion_simulates names grow) s⟩

/-- Only these three (index, body) pairs bypass the plain bracket.
Each is a literal test. The displayed variables are fixed indices. -/
def three (x : Nat) (t : Term) : Term :=
  if x = 0 ∧ t = S ◇ var 0 then S
  else if x = 1 ∧ t = S ◇ var 0 ◇ var 1 then S ◇ var 0
  else if x = 2 ∧ t = S ◇ var 0 ◇ var 1 ◇ var 2 then S ◇ var 0 ◇ var 1
  else block x t

theorem three_ok : Allowed three := by
  intro x t
  unfold three
  split
  · next h => rw [h.1, h.2]; exact .eta rfl
  split
  · next h => rw [h.1, h.2]; exact .eta rfl
  split
  · next h => rw [h.1, h.2]; exact .eta rfl
  exact .plain _ _

theorem three_plain : PlainNames three := by
  intro n
  refine ⟨n + 3, by omega, ?_⟩
  intro t
  unfold three
  split
  · omega
  split
  · omega
  split
  · omega
  rfl

/-- The ordinary S contraction, under the three exceptional brackets.
At the contracted end all three calls use the plain bracket. -/
theorem three_grow : WithBracket three S sMark := by
  have h : WithBracket three (S ◇ var 0 ◇ var 1 ◇ var 2)
      (var 0 ◇ var 2 ◇ (var 1 ◇ var 2)) := .s
  exact WithBracket.abs 0 (.abs 1 (.abs 2 h))

theorem three_simulates {u v} (h : Step u v) : Star (WithBracket three) u v :=
  expansion_simulates three_plain (.single three_grow) h

theorem three_confluence : Confluent (WithBracket three) :=
  expansion_confluence three_ok three_plain (.single three_grow)

theorem plain_no_hit {f x} (hx : occ x f = false) : block x (f ◇ var x) ≠ f := by
  rw [block_eta hx]
  intro h
  have e := congrArg mass h
  simp only [mass] at e
  omega

theorem three_exact {f x} : Hit three f x ↔
    (f = S ∧ x = 0) ∨ (f = S ◇ var 0 ∧ x = 1) ∨
    (f = S ◇ var 0 ◇ var 1 ∧ x = 2) := by
  constructor
  · rintro ⟨fresh, e⟩
    unfold three at e
    split at e
    · next h => exact .inl ⟨e.symm, h.1⟩
    split at e
    · next h => exact .inr (.inl ⟨e.symm, h.1⟩)
    split at e
    · next h => exact .inr (.inr ⟨e.symm, h.1⟩)
    exact (plain_no_hit fresh e).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨rfl, rfl⟩

theorem three_not_one : ¬ OneName three := by
  intro one
  obtain ⟨x, h⟩ := one K
  obtain (⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩) := three_exact.mp h <;> cases e

/-- The expansion can be undone. Confluence does not imply termination. -/
theorem three_cycle : S ≠ sMark ∧ WithBracket three S sMark ∧ Star (WithBracket three) sMark S := by
  refine ⟨(by intro h; cases h), three_grow, ?_⟩
  have p : Star (Aux true) sMark S := Star.lift id Eta43.includeAux (readMark S).shrink
  apply Star.bind id _ p
  intro a b g
  simpa only [inst_id, id] using plain_aux three_plain g var

/-- A partial S application need not be returned by any bracket to move.
Its left child S can expand in an application context. -/
theorem no_test_but_reduces :
    (∀ x, ¬ Hit three (S ◇ (K ◇ I)) x) ∧
    Star (WithBracket three) (S ◇ (K ◇ I)) I := by
  constructor
  · intro x e
    rcases three_exact.mp e with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · have h : Red (S ◇ (K ◇ I) ◇ var 0 ◇ var 1) (var 0 ◇ var 1) :=
      .cons .s (.cons (.left .k) (.single .i))
    have q : Red (S ◇ (K ◇ I)) I := Red.abs 0 (Red.abs 1 h)
    exact Star.bind id (fun step => three_simulates step) q

end Strong.JoinCriterion
