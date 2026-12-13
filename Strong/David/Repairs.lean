import Strong.David.Labels
import Strong.David.Commutation

/-! Positive replacements for Lemmas 24 and 38. No confluence theorem
is imported. The final test strengthens the negative result for Lemma 44. -/

namespace Strong.David.Labels
open L
local infixl:70 " •ₗ " => L.app

/-- Reopen a labelled abstraction with the other variable name. -/
def rename (y x : Nat) : L → L
  | var z => if y = z then var x else var z
  | I i => I i
  | K i => K i
  | S h i => S h i
  | app a b => rename y x a •ₗ rename y x b

theorem rename_fresh {y u} (h : occ y (erase u) = false) (x : Nat) :
    rename y x u = u := by
  induction u with
  | var z => simp [erase, occ] at h; simp [rename, h]
  | app a b ia ib =>
    simp [erase, occ] at h
    rw [rename, ia h.1, ib h.2]
  | _ => rfl

theorem Bracket.reopen {i j x y u v t}
    (a : Bracket i y u t) (b : Bracket j x v t) : i = j ∧ rename y x u = v := by
  induction a generalizing v with
  | hit => cases b; exact ⟨rfl, by simp [rename]⟩
  | const f => cases b; exact ⟨rfl, rename_fresh f x⟩
  | split _ _ ia ib =>
    cases b with
    | split ha hb => exact ⟨rfl, by rw [rename, (ia ha).2, (ib hb).2]⟩

/-- In the second alternative the body occurs after renaming the hole. -/
theorem subterm_renamed {i j x y u u' t t'}
    (a : Bracket i y u t) (b : Bracket j x u' t') (s : Sub t t') :
    Sub t u' ∨ (i = j ∧ Sub (rename y x u) u') := by
  induction b with
  | hit =>
    cases s with
    | here =>
      obtain ⟨e, h⟩ := a.reopen (Bracket.hit (x := x) (i := j))
      exact .inr ⟨e, h.symm ▸ Sub.here⟩
  | const f =>
    cases s with
    | here =>
      obtain ⟨e, h⟩ := a.reopen (Bracket.const (i := j) f)
      exact .inr ⟨e, h.symm ▸ Sub.here⟩
    | left g => cases g; cases a
    | right g => exact .inl g
  | split ha hb ia ib =>
    cases s with
    | here =>
      obtain ⟨e, h⟩ := a.reopen (.split ha hb)
      exact .inr ⟨e, h.symm ▸ Sub.here⟩
    | left g =>
      cases g with
      | here => cases a
      | left h => cases h; cases a
      | right h =>
        rcases ia h with p | ⟨e, p⟩
        · exact .inl (.left p)
        · exact .inr ⟨e, .left p⟩
    | right h =>
      rcases ib h with p | ⟨e, p⟩
      · exact .inl (.right p)
      · exact .inr ⟨e, .right p⟩

/-- Only the constant-pair rule (Definition 10.2), closed under application
and under the fixed unoptimized bracket. -/
inductive Fold : Term → Term → Prop where
  | merge {a b} : Fold (Term.S ◇ (Term.K ◇ a) ◇ (Term.K ◇ b)) (Term.K ◇ (a ◇ b))
  | left {a a' b} : Fold a a' → Fold (a ◇ b) (a' ◇ b)
  | right {a b b'} : Fold b b' → Fold (a ◇ b) (a ◇ b')
  | abs (x : Nat) {a b} : Fold a b → Fold (block x a) (block x b)

theorem Fold.beta {a b} (d : Fold a b) : Beta a b := by
  induction d with
  | merge => exact .merge
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | abs x _ ih => exact .abs x ih

theorem Bracket.collapse {i x a u} (h : Bracket i x a u) :
    Star Fold (erase u) (block x (erase a)) := by
  induction h with
  | hit => simp [erase, block]; exact .refl
  | const f => rw [block_fresh f]; exact .refl
  | @split a b u v _ _ ia ib =>
    have p := (Star.lift (fun t => Term.S ◇ t ◇ erase v) (fun e => Fold.left (.right e)) ia).trans
      (Star.lift (fun t => Term.S ◇ block x (erase a) ◇ t) Fold.right ib)
    refine p.trans ?_
    rw [erase, block]
    split
    · next f => rw [block_fresh f.1, block_fresh f.2]; exact .single .merge
    · exact .refl

/-- Preprocess both erasures by folds. Exactly one beta-subsystem step
then relates the resulting pair. The original erasures need not be related. -/
theorem erase_after_folds {a b} (d : MarkStep a b) :
    ∃ u v, Star Fold (erase a) u ∧ Beta u v ∧ Star Fold (erase b) v := by
  induction d with
  | i => exact ⟨_, _, .refl, .i, .refl⟩
  | k => exact ⟨_, _, .refl, .k, .refl⟩
  | s => exact ⟨_, _, .refl, .s, .refl⟩
  | merge => exact ⟨_, _, .refl, .merge, .refl⟩
  | left _ ih =>
    obtain ⟨_, _, p, q, r⟩ := ih
    exact ⟨_, _, Star.lift (· ◇ _) Fold.left p, .left q, Star.lift (· ◇ _) Fold.left r⟩
  | right _ ih =>
    obtain ⟨_, _, p, q, r⟩ := ih
    exact ⟨_, _, Star.lift (_ ◇ ·) Fold.right p, .right q, Star.lift (_ ◇ ·) Fold.right r⟩
  | @abs i x a b u v _ ha hb ih =>
    obtain ⟨_, _, p, q, r⟩ := ih
    exact ⟨_, _, ha.collapse.trans (Star.lift (block x) (Fold.abs x) p),
      .abs x q, hb.collapse.trans (Star.lift (block x) (Fold.abs x) r)⟩

theorem erase_join {a b} (d : MarkStep a b) :
    ∃ v, Star Beta (erase a) v ∧ Star Beta (erase b) v := by
  obtain ⟨_, v, p, q, r⟩ := erase_after_folds d
  exact ⟨v, (Star.lift id Fold.beta p).trans (.single q), Star.lift id Fold.beta r⟩

end Strong.David.Labels

namespace Strong.David.Peak
open Term

/-- The same peak also refutes the confluence part of Lemma 44.
The first arm needs only I under a bracket followed by shrink. -/
theorem eta43_not_confluent : ¬ Confluent Eta43 := by
  intro cr
  have h : Eta43 (I ◇ (var 0 ◇ var 1)) (var 0 ◇ var 1) := .i
  have p : Star Eta43 source (var 0) := .cons (.abs 1 h) (.single .shrink)
  obtain ⟨d, g, f⟩ := cr p (.single eta_path)
  have e : var 0 = d := fixed (normal_var _) (Star.lift id Eta43.includeAux g)
  have k : other = d := fixed (normal_right _) (Star.lift id Eta43.includeAux f)
  cases e.trans k.symm

end Strong.David.Peak
