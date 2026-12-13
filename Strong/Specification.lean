import Strong.David
import Strong.Minari

/-! Rule-by-rule cross-check with Hindley and Seldin (2008), Definitions 6.5
and 8.15. This judgment has reflexivity and transitivity built in. -/
namespace Strong.Textbook
open Term

inductive Derives : Term → Term → Prop where
  | i {a} : Derives (I ◇ a) a
  | k {a b} : Derives (K ◇ a ◇ b) a
  | s {a b c} : Derives (S ◇ a ◇ b ◇ c) (a ◇ c ◇ (b ◇ c))
  | rho {a} : Derives a a
  | mu {a a' z} : Derives a a' → Derives (z ◇ a) (z ◇ a')
  | nu {a a' z} : Derives a a' → Derives (a ◇ z) (a' ◇ z)
  | tau {a b c} : Derives a b → Derives b c → Derives a c
  | xi (x : Nat) {a b} : Derives a b → Derives (br x a) (br x b)

theorem from_step {a b} (h : Step a b) : Derives a b := by
  induction h with
  | i => exact .i
  | k => exact .k
  | s => exact .s
  | left _ ih => exact .nu ih
  | right _ ih => exact .mu ih
  | abs x _ ih => exact .xi x ih

theorem exact_relation {a b} : Derives a b ↔ Red a b := by
  constructor
  · intro d
    induction d with
    | i => exact .single .i
    | k => exact .single .k
    | s => exact .single .s
    | rho => exact .refl
    | mu _ ih => exact Red.right ih
    | nu _ ih => exact Red.left ih
    | tau _ _ ih ig => exact ih.trans ig
    | xi x _ ih => exact Red.abs x ih
  · intro d
    induction d with
    | refl => exact .rho
    | cons h _ ih => exact .tau (from_step h) ih

def Statement : Prop :=
  ∀ {t a b}, Derives t a → Derives t b → ∃ d, Derives a d ∧ Derives b d

theorem translate (h : Confluent Step) : Statement := by
  intro t a b p q
  obtain ⟨d, ad, bd⟩ := h (exact_relation.mp p) (exact_relation.mp q)
  exact ⟨d, exact_relation.mpr ad, exact_relation.mpr bd⟩

theorem byMinari : Statement := translate Minari.confluence
theorem byDevelopments : Statement := translate David.confluence

end Strong.Textbook
