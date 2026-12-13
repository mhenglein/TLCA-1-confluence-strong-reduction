import Strong.Core

namespace Strong
open Term

-- Avoid pulling classical order instances into proofs about variable equality.
@[scoped simp high] theorem sameAtom (x : Nat) : (x == x) = true :=
  (Nat.beq_eq_true_eq x x).mpr rfl

theorem distinctAtoms {x y : Nat} (h : x ≠ y) : (x == y) = false := by
  cases e : x == y with
  | false => rfl
  | true => exact (h ((Nat.beq_eq_true_eq x y).mp e)).elim

namespace Star
variable {α β : Type} {R : α → α → Prop} {P : β → β → Prop} {a b c : α}

theorem single (h : R a b) : Star R a b := .cons h .refl

theorem trans (h : Star R a b) (g : Star R b c) : Star R a c := by
  induction h with
  | refl => exact g
  | cons h _ ih => exact .cons h (ih g)

theorem lift (f : α → β) (hf : ∀ {u v}, R u v → P (f u) (f v))
    (h : Star R a b) : Star P (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | cons h _ ih => exact .cons (hf h) ih

theorem bind (f : α → β) (hf : ∀ {u v}, R u v → Star P (f u) (f v))
    (h : Star R a b) : Star P (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | cons h _ ih => exact (hf h).trans ih

end Star

theorem Red.left {a a' b} (h : Red a a') : Red (a ◇ b) (a' ◇ b) :=
  Star.lift (· ◇ b) Step.left h

theorem Red.right {a b b'} (h : Red b b') : Red (a ◇ b) (a ◇ b') :=
  Star.lift (a ◇ ·) Step.right h

theorem Red.app {a a' b b'} (h : Red a a') (g : Red b b') : Red (a ◇ b) (a' ◇ b') :=
  (Red.left h).trans (Red.right g)

theorem Red.abs (x : Nat) {a b} (h : Red a b) : Red (br x a) (br x b) :=
  Star.lift (br x) (Step.abs x) h

theorem occ_bound {x t} (h : bound t ≤ x) : occ x t = false := by
  induction t with
  | var y => simp [bound] at h; simp [occ]; omega
  | app a b ia ib =>
    simp [bound] at h
    simp [occ, ia (by omega), ib (by omega)]
  | _ => rfl

theorem subst_fresh {x u t} (h : occ x t = false) : subst x u t = t := by
  induction t with
  | var y => simp [occ] at h; simp [subst, h]
  | app a b ia ib =>
    simp [occ] at h
    rw [subst, ia h.1, ib h.2]
  | _ => rfl

theorem br_fresh {x t} (h : occ x t = false) : br x t = K ◇ t := by
  cases t with
  | var y => simp [occ] at h; simp [br, h]
  | app a b => simp [occ] at h; rw [br, if_pos h]
  | _ => rfl

theorem br_eta {x a} (h : occ x a = false) : br x (a ◇ var x) = a := by
  simp [br, occ, h]

theorem br_beta (x : Nat) (a u : Term) : Red (br x a ◇ u) (subst x u a) := by
  induction a with
  | var y =>
    by_cases h : x = y
    · simp [br, subst, h]; exact .single .i
    · simp [br, subst, h]; exact .single .k
  | app a b ia ib =>
    rw [br, subst]
    split
    · next h =>
        rw [subst_fresh h.1, subst_fresh h.2]
        exact .single .k
    · split
      · next h =>
          rw [subst_fresh h.1, h.2]
          simp [subst]
          exact .refl
      · exact .cons .s (Red.app ia ib)
  | _ => exact .single .k

theorem Red.ext {x a b} (ha : occ x a = false) (hb : occ x b = false)
    (h : Red (a ◇ var x) (b ◇ var x)) : Red a b := by
  simpa only [br_eta ha, br_eta hb] using Red.abs x h

theorem Red.eta (a : Term) : Red (S ◇ (K ◇ a) ◇ I) a := by
  have h := occ_bound (x := bound a) (t := a) (Nat.le_refl _)
  exact Red.ext (by simp [occ, h]) h (.cons .s (Red.app (.single .k) (.single .i)))

theorem Red.merge (a b : Term) : Red (S ◇ (K ◇ a) ◇ (K ◇ b)) (K ◇ (a ◇ b)) := by
  let x := bound (a ◇ b)
  have h : occ x (a ◇ b) = false := occ_bound (Nat.le_refl _)
  have f : occ x (S ◇ (K ◇ a) ◇ (K ◇ b)) = false := by simpa [occ] using h
  have r : Red (S ◇ (K ◇ a) ◇ (K ◇ b) ◇ var x) (a ◇ b) :=
    .cons .s (Red.app (.single .k) (.single .k))
  simpa only [br_eta f, br_fresh h] using Red.abs x r

end Strong
