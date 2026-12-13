import Strong.David.Peak
import Strong.David.Substitution

namespace Strong.David
open Term

/-- Definition 43, with the same closure under both application positions. -/
inductive Eta43 : Term → Term → Prop where
  | i {a} : Eta43 (I ◇ a) a
  | k {a b} : Eta43 (K ◇ a ◇ b) a
  | shrink {a} : Eta43 (S ◇ (K ◇ a) ◇ I) a
  | left {a b c} : Eta43 a b → Eta43 (a ◇ c) (b ◇ c)
  | right {a b c} : Eta43 a b → Eta43 (c ◇ a) (c ◇ b)
  | abs (x : Nat) {a b} : Eta43 a b → Eta43 (block x a) (block x b)

theorem Eta43.includeAux {a b} (h : Eta43 a b) : Aux true a b := by
  induction h with
  | i => exact .i
  | k => exact .k
  | shrink => exact .shrink rfl
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | abs x _ ih => exact .abs x ih

theorem betaAux {a b} (h : Beta a b) : Aux true a b := by
  induction h with
  | i => exact .i
  | k => exact .k
  | s => exact .s
  | merge => exact .merge
  | shrink e => cases e
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | abs x _ ih => exact .abs x ih

def Commute (R T : Term → Term → Prop) : Prop :=
  ∀ {a b c}, Star R a b → Star T a c → ∃ d, Star T b d ∧ Star R c d

namespace Peak

def middle := S ◇ (K ◇ var 0) ◇ I

theorem beta_path : Beta source middle := by
  have h : Beta (I ◇ (var 0 ◇ var 1)) (var 0 ◇ var 1) := .i
  exact .abs 1 h

theorem eta_path : Eta43 source other := .right .shrink

theorem read_body {x t a} (h : t = block x a) : run (var x) t = a := by
  rw [h, run_block, subst_same]

theorem normal_Kv : Normal (K ◇ var 0) := by
  intro b h
  generalize e : K ◇ var 0 = a at h
  cases h <;> try cases e
  · next g => exact normal_K g
  · next g => exact normal_var _ g
  · next x a _ g =>
      rw [← read_body e] at g
      exact normal_var _ g

theorem normal_SKv : Normal (S ◇ (K ◇ var 0)) := by
  intro b h
  generalize e : S ◇ (K ◇ var 0) = a at h
  cases h <;> try cases e
  · next g => exact normal_S g
  · next g => exact normal_Kv g
  · next x a _ _ =>
      have f : Shape (S ◇ (K ◇ var 0)) := e.symm ▸ block_shape x a
      cases f

theorem normal_vv (x : Nat) : Normal (var 0 ◇ var x) := by
  intro b h
  generalize e : var 0 ◇ var x = a at h
  cases h <;> try cases e
  · next g => exact normal_var _ g
  · next g => exact normal_var _ g
  · next z a _ _ =>
      have f : Shape (var 0 ◇ var x) := e.symm ▸ block_shape z a
      cases f

theorem middle_step {t} (h : Eta43 middle t) : t = var 0 := by
  unfold middle at h
  generalize e : S ◇ (K ◇ var 0) ◇ I = a at h
  cases h <;> try cases e
  · rfl
  · next g => exact (normal_SKv g.includeAux).elim
  · next g => exact (normal_I g.includeAux).elim
  · next x a _ g =>
      rw [← read_body e] at g
      exact (normal_vv x g.includeAux).elim

/-- A beta/eta peak with no square, contrary to the commutation in Lemma 44. -/
theorem not_commute : ¬ Commute Beta Eta43 := by
  intro f
  obtain ⟨d, e, b⟩ := f (.single beta_path) (.single eta_path)
  have q : other = d := fixed (normal_right 0) (Star.lift id betaAux b)
  subst d
  generalize h : middle = m at e
  cases e with
  | refl => cases h
  | cons g rest =>
    subst m
    rw [middle_step g] at rest
    have z : var 0 = other := fixed (normal_var 0) (Star.lift id Eta43.includeAux rest)
    cases z

end Peak
end Strong.David
