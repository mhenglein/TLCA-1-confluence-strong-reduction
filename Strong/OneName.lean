import Strong.BracketPolicy

/-!
A single fresh name for each term suffices, even if two terms have no
successful name in common. We transport each strong step separately.
The proof uses David's substitution lemmas for the canonical bracket.
-/
namespace Strong.JoinCriterion
open Term
open David (block inst protect br_inst occ_block occ_br inst_id)

def OneName (B : Nat → Term → Term) : Prop :=
  ∀ f, ∃ x, occ x f = false ∧ B x (f ◇ var x) = f

variable {B : Nat → Term → Term}

/-- Applying any permitted bracket implements substitution by ordinary
contractions. The argument need not be a variable. -/
theorem apply_choice {x a u} (p : Choice x a u) (v : Term) :
    Star (WithBracket B) (u ◇ v) (subst x v a) := by
  induction p with
  | i => rw [subst, if_pos rfl]; exact .single .i
  | k h => rw [subst_fresh h]; exact .single .k
  | eta h => rw [subst, subst_fresh h, subst, if_pos rfl]; exact .refl
  | pair _ _ ih ig => exact .cons .s (WithBracket.app ih ig)

theorem reapply {x a u} (p : Choice x a u) : Star (WithBracket B) (u ◇ var x) a := by
  simpa only [David.subst_same] using apply_choice (B := B) p (var x)

theorem support (z : Nat) (σ : Nat → Term) (a : Term) :
    occ z (inst σ a) = false ↔ ∀ y, occ y a = true → occ z (σ y) = false := by
  induction a with
  | var i => simp [inst, occ]
  | app a b ia ib => simp [inst, occ, ia, ib, or_imp, forall_and]
  | _ => simp [inst, occ]

theorem survives {a b} (h : Step a b) {i} (hv : occ i b = true) : occ i a = true := by
  induction h with
  | i | k => simp [occ, hv]
  | s =>
    simp only [occ, Bool.false_or, Bool.or_eq_true] at hv ⊢
    rcases hv with (ha | hc) | (hb | hc)
    · exact .inl (.inl ha)
    · exact .inr hc
    · exact .inl (.inr hb)
    · exact .inr hc
  | left _ ih => simp [occ] at hv ⊢; exact hv.imp_left ih
  | right _ ih => simp [occ] at hv ⊢; exact hv.imp_right ih
  | abs x _ ih =>
    simp [occ_br] at hv ⊢
    exact ⟨ih hv.1, hv.2⟩

/-- We never rename a path of WithBracket. We first choose the name for
the instantiated source, then build the inner path using that very name. -/
theorem simulate_inst (ok : Allowed B) (one : OneName B) {a b}
    (h : Step a b) (σ : Nat → Term) :
    Star (WithBracket B) (inst σ a) (inst σ b) := by
  induction h generalizing σ with
  | i => exact .single .i
  | k => exact .single .k
  | s => exact .single .s
  | left _ ih => exact WithBracket.app (ih σ) .refl
  | right _ ih => exact WithBracket.app .refl (ih σ)
  | @abs x a b h ih =>
    obtain ⟨z, hz, eta⟩ := one (inst σ (br x a))
    have ha : occ z (inst σ (block x a)) = false := by
      rw [support] at hz ⊢
      simpa only [occ_block, occ_br] using hz
    have hb : occ z (inst σ (block x b)) = false := by
      rw [support] at hz ⊢
      intro y hy
      apply hz
      simp only [occ_block, occ_br, Bool.and_eq_true] at hy ⊢
      exact ⟨survives h hy.1, hy.2⟩
    rw [← br_inst ha] at eta
    rw [← br_inst ha, ← br_inst hb]
    let τ := protect σ x z
    have start := reapply (B := B) (Choice.canonical z (inst τ a))
    have path := Star.lift (B z) (WithBracket.abs z) (start.trans (ih τ))
    rw [eta] at path
    exact path.trans (optimize (ok z (inst τ b)))

theorem simulate (ok : Allowed B) (one : OneName B) {a b} (h : Step a b) :
    Star (WithBracket B) a b := by
  simpa only [inst_id] using simulate_inst ok one h var

/-- This proof uses the development route to join the original paths.
The simulation then implements the join in the chosen system. -/
theorem one_name_confluence (ok : Allowed B) (one : OneName B) : Confluent (WithBracket B) := by
  intro t a b p q
  obtain ⟨_, r, s⟩ := common_reduct David.confluence (sound ok) (sound ok) p q
  exact ⟨_, Star.bind id (simulate ok one) r, Star.bind id (simulate ok one) s⟩

theorem outer_simulates {a b} (h : Step a b) : Star (WithBracket outer) a b := by
  apply simulate outer_ok _ h
  intro f
  have e : occ (bound f) f = false := occ_bound (Nat.le_refl _)
  exact ⟨_, e, outer_eta e⟩

/-- Use only the variable just beyond the largest index in f. For closed
terms choose 0. At every other input fall back to the plain bracket. -/
def designated (x : Nat) : Term → Term
  | .app f a => if x = bound f ∧ a = var x then f else block x (f ◇ a)
  | t => block x t

theorem designated_ok : Allowed designated := by
  intro x t
  cases t with
  | app f a =>
    rw [designated]; split
    · next e => rw [e.2]; exact .eta (occ_bound (Nat.le_of_eq e.1.symm))
    · exact .plain _ _
  | _ => exact .plain _ _

theorem designated_one : OneName designated := by
  intro f
  exact ⟨bound f, occ_bound (Nat.le_refl _), by rw [designated, if_pos ⟨rfl, rfl⟩]⟩

theorem designated_confluence : Confluent (WithBracket designated) :=
  one_name_confluence designated_ok designated_one

theorem designated_var {x i} (h : designated x (var i ◇ var x) = var i) : x = i + 1 := by
  rw [designated] at h
  split at h
  · next e => exact e.1
  · exact (David.shape_noVar (h ▸ David.block_shape x (var i ◇ var x))).elim

/-- A pair that actually joins, with no successful name in common. -/
def exampleSource := S ◇ (K ◇ I) ◇ (K ◇ var 0 ◇ var 1)

theorem no_shared_name : ¬ ∃ x, designated x (exampleSource ◇ var x) = exampleSource ∧
    designated x (var 0 ◇ var x) = var 0 := by
  rintro ⟨x, a, b⟩
  have e : x = 1 := designated_var b
  subst x
  cases a

/-- Lifting with the source's name 2 gives an unoptimized target.
The single explicit shrink then finishes the path. -/
theorem different_names :
    Star (WithBracket designated) exampleSource (S ◇ (K ◇ var 0) ◇ I) ∧
    WithBracket designated (S ◇ (K ◇ var 0) ◇ I) (var 0) := by
  have p : Star (WithBracket designated) (exampleSource ◇ var 2) (var 0 ◇ var 2) :=
    .cons .s (.cons (.left .k) (.cons .i (.single (.left .k))))
  exact ⟨Star.lift (designated 2) (WithBracket.abs 2) p, .shrink⟩

end Strong.JoinCriterion
