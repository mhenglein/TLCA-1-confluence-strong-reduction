import Strong.David.System

namespace Strong.David
open Term

def inst (σ : Nat → Term) : Term → Term
  | var y => σ y
  | I => I
  | K => K
  | S => S
  | app a b => inst σ a ◇ inst σ b

def one (x : Nat) (u : Term) (i : Nat) : Term := if x = i then u else var i

theorem inst_one (x : Nat) (u a : Term) : inst (one x u) a = subst x u a := by
  induction a <;> simp_all [inst, one, subst]

theorem inst_id (a : Term) : inst var a = a := by induction a <;> simp_all [inst]

theorem subst_same (x : Nat) (a : Term) : subst x (var x) a = a := by
  induction a with
  | var y => by_cases h : x = y <;> simp [subst, h]
  | app a b ia ib => rw [subst, ia, ib]
  | _ => rfl

def protect (σ : Nat → Term) (x z : Nat) (i : Nat) : Term :=
  if x = i then var z else σ i

theorem inst_fresh {x a} (σ : Nat → Term) (z : Nat) (h : occ x a = false) :
    inst (protect σ x z) a = inst σ a := by
  induction a with
  | var y => simp [occ] at h; simp [inst, protect, h]
  | app a b ia ib => simp [occ] at h; rw [inst, ia h.1, ib h.2, inst]
  | _ => rfl

theorem occ_inst {y t} {σ τ : Nat → Term}
    (h : ∀ i, occ y (σ i) = occ y (τ i)) : occ y (inst σ t) = occ y (inst τ t) := by
  induction t with
  | var i => exact h i
  | app a b ia ib => simp only [inst, occ, ia, ib]
  | _ => rfl

theorem occ_br (x y : Nat) (t : Term) :
    occ y (br x t) = (occ y t && !(y == x)) := by
  induction t with
  | var z =>
    rw [br]; split
    · next h => subst z; simp [occ]
    · next h => by_cases hy : y = x <;> simp [occ, hy, h]
  | app a b ia ib =>
    rw [br]; split
    · next h => by_cases hy : y = x <;> simp [occ, hy, h.1, h.2]
    · split
      · next h =>
          rw [h.2]; by_cases hy : y = x
          · subst y; simp [occ, h.1]
          · simp [occ, distinctAtoms hy]
      · simp only [occ, ia, ib]; cases (y == x) <;> simp
  | _ => simp [br, occ]

/-- The new hole occurs exactly where the old hole did. -/
theorem occ_protect {σ : Nat → Term} {x z a}
    (h : occ z (inst σ (block x a)) = false) :
    occ z (inst (protect σ x z) a) = occ x a := by
  induction a with
  | var y =>
    by_cases e : x = y
    · simp [inst, protect, e, occ]
    · simp [block, e, inst, occ] at h
      simp [inst, protect, e, h, occ]
  | app a b ia ib =>
    by_cases e : occ x a = false ∧ occ x b = false
    · have q : occ x (a ◇ b) = false := by simp [occ, e]
      rw [inst_fresh σ z q, q]
      rw [block_fresh q, inst, occ] at h
      exact h
    · rw [block, if_neg e] at h
      simp [inst, occ] at h
      rw [inst, occ, ia h.1, ib h.2, occ]
  | _ => rfl

theorem block_inst {σ : Nat → Term} {x z a}
    (h : occ z (inst σ (block x a)) = false) :
    block z (inst (protect σ x z) a) = inst σ (block x a) := by
  induction a with
  | var y =>
    by_cases e : x = y
    · simp [inst, protect, e, block]
    · have q : occ z (σ y) = false := by simpa [block, e, inst, occ] using h
      simp [inst, protect, e, block, block_fresh q]
  | app a b ia ib =>
    have q := occ_protect h
    by_cases e : occ x a = false ∧ occ x b = false
    · have p : occ x (a ◇ b) = false := by simp [occ, e]
      rw [block_fresh (q.trans p), inst_fresh σ z p, block_fresh p, inst, inst]; rfl
    · rw [block, if_neg e] at h ⊢
      simp [inst, occ] at h
      rw [inst, block, occ_protect h.1, occ_protect h.2, if_neg e, ia h.1, ib h.2]
      rfl
  | _ => rfl

theorem br_inst {σ : Nat → Term} {x z a}
    (h : occ z (inst σ (block x a)) = false) :
    br z (inst (protect σ x z) a) = inst σ (br x a) := by
  induction a with
  | var y =>
    by_cases e : x = y
    · simp [inst, protect, e, br]
    · have q : occ z (σ y) = false := by simpa [block, e, inst, occ] using h
      simp [inst, protect, e, br, br_fresh q]
  | app a b ia ib =>
    have q := occ_protect h
    by_cases e : occ x a = false ∧ occ x b = false
    · have p : occ x (a ◇ b) = false := by simp [occ, e]
      rw [br_fresh (q.trans p), inst_fresh σ z p, br_fresh p, inst, inst]; rfl
    · rw [block, if_neg e] at h
      simp [inst, occ] at h
      have ve : inst (protect σ x z) b = var z ↔ b = var x := by
        constructor
        · intro m
          have o := occ_protect h.2
          rw [m] at o
          cases b with
          | var y => simp [occ] at o; exact congrArg var o.symm
          | app _ _ => cases m
          | _ => cases m
        · intro m; simp [m, inst, protect]
      rw [inst, br, occ_protect h.1, occ_protect h.2, if_neg e, br, if_neg e]
      simp only [ve]
      split
      · next p => exact inst_fresh σ z p.1
      · rw [ia h.1, ib h.2]; rfl
  | _ => rfl

/-- Running an abstraction is combinatory substitution, including on noncanonical shapes. -/
def run (u : Term) : Term → Term
  | I => u
  | app K t => t
  | app (app S a) b => run u a ◇ run u b
  | t => t ◇ u

theorem run_block (x : Nat) (a u : Term) : run u (block x a) = subst x u a := by
  induction a with
  | var y => by_cases e : x = y <;> simp [block, subst, e, run]
  | app a b ia ib =>
    rw [block, subst]; split
    · next h => rw [subst_fresh h.1, subst_fresh h.2]; rfl
    · rw [run, ia, ib]
  | _ => rfl

theorem block_inj {x a b} (h : block x a = block x b) : a = b := by
  simpa only [run_block, subst_same] using congrArg (run (var x)) h

theorem block_open {x y a} (h : occ x (block y a) = false) :
    block x (subst y (var x) a) = block y a := by
  have p := block_inst (σ := var) (x := y) (z := x) (a := a) (by rwa [inst_id])
  rw [inst_id] at p
  rw [← inst_one]; exact p

theorem br_open {x y a} (h : occ x (block y a) = false) :
    br x (subst y (var x) a) = br y a := by
  have p := br_inst (σ := var) (x := y) (z := x) (a := a) (by rwa [inst_id])
  rw [inst_id] at p
  rw [← inst_one]; exact p

theorem inst_run (σ : Nat → Term) (u : Term) {a} (h : Shape a) :
    inst σ (run u a) = run (inst σ u) (inst σ a) := by
  induction h with
  | i => rfl
  | k => rfl
  | s _ _ ia ib => rw [run, inst, ia, ib]; rfl

end Strong.David
