import Strong.David.Transfer

namespace Strong.David
open Term

theorem mark_apply (x : Nat) (a : Term) :
    Joined (mark (br x a) ◇ var x) (mark a) := by
  induction a with
  | var y =>
    rw [br]; split
    · next e => subst y; exact mark_i (.v _)
    · exact mark_k (.v _) (.v _)
  | app a b ia ib =>
    rw [br]; split
    · exact mark_k (pureMark (a ◇ b)) (.v _)
    · split
      · next h => rw [h.2]; exact joinMark (a ◇ var x)
      · exact (mark_s (pureMark _) (pureMark _) (.v x)).trans (ia.app ib)
  | _ => exact mark_k (pureMark _) (.v _)

theorem mark_abs (x : Nat) (a : Term) :
    Joined (mark (br x a)) (block x (mark a)) := by
  have f : occ x (mark (br x a)) = false := by
    rw [(readMark _).occ_eq, occ_br]; simp
  exact (Joined.single (.eta x f (pureMark _).refl)).symm.trans
    (Joined.abs x (mark_apply x a))

theorem mark_step {a b} (h : Step a b) : Joined (mark a) (mark b) := by
  induction h with
  | i => exact mark_i (pureMark _)
  | k => exact mark_k (pureMark _) (pureMark _)
  | s => exact mark_s (pureMark _) (pureMark _) (pureMark _)
  | left _ ih => exact ih.app (joinMark _)
  | right _ ih => exact (joinMark _).app ih
  | abs x _ ih => exact (mark_abs x _).trans ((Joined.abs x ih).trans (mark_abs x _).symm)

theorem mark_red {a b} (h : Red a b) : Joined (mark a) (mark b) := by
  induction h with
  | refl => exact joinMark _
  | cons f _ ih => exact (mark_step f).trans ih

/-- A repair of the auxiliary-system route using intact abstraction marks.
The proof does not use confluence of David's unrestricted Definition 10. -/
theorem confluence : Confluent Step := by
  intro a b c f g
  exact ((mark_red f).symm.trans (mark_red g)).project (readMark b) (readMark c)

end Strong.David
