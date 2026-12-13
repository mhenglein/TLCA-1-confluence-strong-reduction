import Strong.Minimum

/-!
Changing one output outside the successful inputs can destroy confluence
while preserving *all* the answers on inputs of the form f x.
-/
namespace Strong.JoinCriterion
open Term David

def rhs : Term := var 0 ◇ var 2 ◇ (var 1 ◇ var 2)

/-- Optimize the two children of the contracted S body instead of leaving them plain. -/
def stalled (x : Nat) (t : Term) :=
  if x = 2 ∧ t = rhs then S ◇ var 0 ◇ var 1 else three x t

theorem stalled_ok : Allowed stalled := by
  intro x t
  unfold stalled
  split
  · next e =>
    rw [e.1, e.2]
    exact .pair (.eta rfl) (.eta rfl)
  · exact three_ok _ _

theorem same_tests (x : Nat) (f : Term) :
    stalled x (f ◇ var x) = three x (f ◇ var x) := by
  unfold stalled
  split
  · next e => cases e.2
  · rfl

theorem stalled_exact {f x} : Hit stalled f x ↔ Hit three f x := by
  unfold Hit
  rw [same_tests]

namespace Stall
open David.Peak

theorem first_fixed : Normal (S ◇ var 0) := by
  intro t h
  generalize e : S ◇ var 0 = a at h
  cases h <;> try cases e
  · next g => exact normal_S g
  · next g => exact normal_var _ g
  · next x t _ _ =>
    have f : Shape (S ◇ var 0) := e.symm ▸ block_shape x t
    cases f

theorem second_fixed : Normal (S ◇ var 0 ◇ var 1) := by
  intro t h
  generalize e : S ◇ var 0 ◇ var 1 = a at h
  cases h <;> try cases e
  · next g => exact first_fixed g
  · next g => exact normal_var _ g
  · next x t _ _ =>
    have f : Shape (S ◇ var 0 ◇ var 1) := e.symm ▸ block_shape x t
    cases f with | s l _ => exact shape_noVar l

theorem rhs_fixed : Normal rhs :=
  fun g => Minimum.Variables.inert Choice.plain (original.mpr g)
    (.app (.app .atom .atom) (.app .atom .atom))

theorem third_step {t} (h : Aux true (S ◇ var 0 ◇ var 1 ◇ var 2) t) : t = rhs := by
  generalize e : S ◇ var 0 ◇ var 1 ◇ var 2 = a at h
  cases h <;> try cases e
  · rfl
  · next g => exact (second_fixed g).elim
  · next g => exact (normal_var _ g).elim
  · next x t _ _ =>
    have f : Shape (S ◇ var 0 ◇ var 1 ◇ var 2) := e.symm ▸ block_shape x t
    cases f

theorem third_fixed {t} (h : Star (Aux true) (S ◇ var 0 ◇ var 1 ◇ var 2) t) :
    stalled 2 t = S ◇ var 0 ◇ var 1 := by
  cases h with
  | refl => rfl
  | cons p q =>
    rw [third_step p] at q
    rw [← fixed rhs_fixed q]
    rfl

/-- Every exceptional output can also be obtained by one or two ordinary shrinks. -/
theorem target (x : Nat) (t : Term) : Star (Aux true) (block x t) (stalled x t) := by
  unfold stalled
  split
  · next e =>
    rw [e.1, e.2]
    exact aux_app (.single (.right (.shrink rfl))) (.single (.shrink rfl))
  unfold three
  split
  · next e => rw [e.1, e.2]; exact .single (.shrink rfl)
  split
  · next e => rw [e.1, e.2]; exact .single (.shrink rfl)
  split
  · next e => rw [e.1, e.2]; exact .single (.shrink rfl)
  exact .refl

theorem lift (x : Nat) {a b} (p : Star (Aux true) a b) :
    Star (Aux true) (stalled x a) (stalled x b) := by
  by_cases r : x = 2 ∧ a = rhs
  · rw [r.2] at p ⊢; rw [← fixed rhs_fixed p]; exact .refl
  by_cases i : x = 0 ∧ a = S ◇ var 0
  · rw [i.2] at p ⊢; rw [← fixed first_fixed p]; exact .refl
  by_cases j : x = 1 ∧ a = S ◇ var 0 ◇ var 1
  · rw [j.2] at p ⊢; rw [← fixed second_fixed p]; exact .refl
  by_cases k : x = 2 ∧ a = S ◇ var 0 ◇ var 1 ◇ var 2
  · rw [k.2] at p ⊢; rw [k.1, third_fixed p]; exact .refl
  have e : stalled x a = block x a := by simp only [stalled, three, if_neg r, if_neg i, if_neg j, if_neg k]
  rw [e]
  exact (Star.lift (block x) (Aux.abs x) p).trans (target x b)

theorem into_aux {a b} (p : WithBracket stalled a b) : Star (Aux true) a b := by
  induction p with
  | i => exact .single .i
  | k => exact .single .k
  | s => exact .single .s
  | merge => exact .single .merge
  | shrink => exact .single (.shrink rfl)
  | left _ ih => exact aux_app ih .refl
  | right _ ih => exact aux_app .refl ih
  | abs x _ ih => exact lift x ih

end Stall

theorem stalled_paths {a b} :
    Star (WithBracket stalled) a b ↔ Star (Aux true) a b := by
  have names : PlainNames stalled := by
    intro n
    obtain ⟨z, hz, p⟩ := three_plain (n+3)
    refine ⟨z, by omega, fun t => ?_⟩
    rw [stalled, if_neg (by omega), p]
  refine ⟨Star.bind id Stall.into_aux, Star.bind id ?_⟩
  intro u v step
  simpa only [inst_id, id] using plain_aux names step var

theorem stalled_not_confluent : ¬ Confluent (WithBracket stalled) := by
  intro h
  apply David.Peak.not_confluent
  intro t a b p q
  obtain ⟨d, r, s⟩ := h (stalled_paths.mpr p) (stalled_paths.mpr q)
  exact ⟨d, stalled_paths.mp r, stalled_paths.mp s⟩

theorem tests_do_not_determine_confluence :
    ∃ A D, Allowed A ∧ Allowed D ∧ (∀ x f, A x (f ◇ var x) = D x (f ◇ var x)) ∧
      Confluent (WithBracket A) ∧ ¬ Confluent (WithBracket D) :=
  ⟨three, stalled, three_ok, stalled_ok, fun x f => (same_tests x f).symm,
   three_confluence, stalled_not_confluent⟩

end Strong.JoinCriterion
