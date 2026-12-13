import Strong.Comparison
import Strong.David.Commutation

namespace Strong.Examples
open Term

/-- One syntactic step that weak context reduction alone cannot perform. -/
theorem under_bracket : Step (S ◇ K ◇ I) I :=
  .abs 0 (show Step (K ◇ var 0 ◇ var 0) (var 0) from .k)

/-- Both orders of contracting S K I a, for every open or closed a. -/
theorem worked (a : Term) :
    Step (S ◇ K ◇ I ◇ a) (K ◇ a ◇ (I ◇ a)) ∧ Step (K ◇ a ◇ (I ◇ a)) a ∧
    Step (S ◇ K ◇ I ◇ a) (I ◇ a) ∧ Step (I ◇ a) a :=
  ⟨.s, .k, .left under_bracket, .i⟩

/-- The source bracket is optimized identically in both steps. Only the
choice at the result changes. Both answers reduce to f in the original system. -/
theorem choices {x f} (h : occ x f = false) :
    Flexible (S ◇ (K ◇ I) ◇ f) f ∧
    Flexible (S ◇ (K ◇ I) ◇ f) (S ◇ (K ◇ f) ◇ I) ∧ Red (S ◇ (K ◇ f) ◇ I) f := by
  have src : Choice x (I ◇ (f ◇ var x)) (S ◇ (K ◇ I) ◇ f) := .pair (.k rfl) (.eta h)
  exact ⟨.abs src (.eta h) .i, .abs src (.pair (.k h) .i) .i, Red.eta _⟩

end Strong.Examples
