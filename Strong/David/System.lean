import Strong.Basic

namespace Strong.David
open Term

/-- David's Definition 9. This bracket has no eta shortcut. -/
def block (x : Nat) : Term → Term
  | var y => if x = y then I else K ◇ var y
  | I => K ◇ I
  | K => K ◇ K
  | S => K ◇ S
  | app a b =>
    if occ x a = false ∧ occ x b = false then K ◇ (a ◇ b)
    else S ◇ block x a ◇ block x b

/-- Definition 10, closed under application. Set `eta` to false to omit rule 3. -/
inductive Aux (eta : Bool) : Term → Term → Prop where
  | i {a} : Aux eta (I ◇ a) a
  | k {a b} : Aux eta (K ◇ a ◇ b) a
  | s {a b c} : Aux eta (S ◇ a ◇ b ◇ c) (a ◇ c ◇ (b ◇ c))
  | merge {a b} : Aux eta (S ◇ (K ◇ a) ◇ (K ◇ b)) (K ◇ (a ◇ b))
  | shrink {a} : eta = true → Aux eta (S ◇ (K ◇ a) ◇ I) a
  | left {a a' b} : Aux eta a a' → Aux eta (a ◇ b) (a' ◇ b)
  | right {a b b'} : Aux eta b b' → Aux eta (a ◇ b) (a ◇ b')
  | abs (x : Nat) {a b} : Aux eta a b → Aux eta (block x a) (block x b)

abbrev Beta := Aux false

/-- The unlabelled abstraction shapes implicit in Definition 15. -/
inductive Shape : Term → Prop where
  | i : Shape I
  | k {a} : Shape (K ◇ a)
  | s {a b} : Shape a → Shape b → Shape (S ◇ a ◇ b)

theorem block_shape (x : Nat) (a : Term) : Shape (block x a) := by
  induction a with
  | var y => rw [block]; split; exact .i; exact .k
  | app a b ia ib => rw [block]; split; exact .k; exact .s ia ib
  | _ => exact .k

theorem block_fresh {x t} (h : occ x t = false) : block x t = K ◇ t := by
  cases t with
  | var y => simp [occ] at h; simp [block, h]
  | app a b => simp [occ] at h; rw [block, if_pos h]
  | _ => rfl

theorem occ_block (x y : Nat) (a : Term) :
    occ y (block x a) = (occ y a && !(y == x)) := by
  induction a with
  | var z =>
    rw [block]
    split
    · next h => subst z; simp [occ]
    · next h => by_cases hy : y = x <;> simp [occ, hy, h]
  | app a b ia ib =>
    rw [block]
    split
    · next h => by_cases hy : y = x <;> simp [occ, hy, h.1, h.2]
    · simp only [occ, ia, ib]; cases (y == x) <;> simp
  | _ => simp [block, occ]

theorem shape_noVar {n} : ¬ Shape (var n) := by intro h; cases h

end Strong.David
