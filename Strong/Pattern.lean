import Strong.ThreeTests
import Strong.Opening

/-! The three tests up to renaming. No index plays a special role. -/
namespace Strong.JoinCriterion
open Term David

/-- The same opening argument covers the literal table from Section 5. -/
theorem three_from_plain : FromPlain three := by
  intro x t
  unfold three
  split
  · next e => rw [e.1, e.2]; exact .single .shrink
  split
  · next e => rw [e.1, e.2]; exact .single .shrink
  split
  · next e => rw [e.1, e.2]; exact .single .shrink
  · exact .refl

theorem three_via_opening : Confluent (WithBracket three) :=
  FromPlain.confluence three_ok three_from_plain (.single three_grow)

/-- Unsaturated S, with distinct variable arguments. -/
def prefixS : Term → Bool
  | S => true
  | S ◇ var _ => true
  | S ◇ var a ◇ var b => a != b
  | _ => false

/-- Use eta exactly on the three variable patterns and use B otherwise. -/
def uniform (x : Nat) : Term → Term
  | f ◇ a => if prefixS f = true ∧ occ x f = false ∧ a = var x then f
             else block x (f ◇ a)
  | t => block x t

theorem uniform_ok : Allowed uniform := by
  intro x t
  cases t with
  | app f a =>
    rw [uniform]
    split
    · next h => rw [h.2.2]; exact .eta h.2.1
    · exact .plain _ _
  | _ => exact .plain _ _

theorem uniform_from_plain : FromPlain uniform := by
  intro x t
  cases t with
  | app f a =>
    rw [uniform]
    split
    · next h => rw [h.2.2, block_eta h.2.1]; exact .single .shrink
    · exact .refl
  | _ => exact .refl

theorem uniform_grow : WithBracket uniform S sMark := by
  have c : WithBracket uniform (S ◇ var 0 ◇ var 1 ◇ var 2)
      (var 0 ◇ var 2 ◇ (var 1 ◇ var 2)) := .s
  exact WithBracket.abs 0 (.abs 1 (.abs 2 c))

theorem uniform_simulates {a b} (p : Step a b) : Star (WithBracket uniform) a b :=
  FromPlain.simulate uniform_ok uniform_from_plain (.single uniform_grow) p

theorem uniform_confluence : Confluent (WithBracket uniform) :=
  FromPlain.confluence uniform_ok uniform_from_plain (.single uniform_grow)

/-- This example cannot use the theorem requiring unboundedly many plain indices. -/
theorem uniform_no_plain : ¬ PlainNames uniform := by
  intro h
  obtain ⟨x, _, eq⟩ := h 0
  have e := eq (S ◇ var x)
  rw [block_eta (a := S) rfl, uniform, if_pos ⟨rfl,rfl,rfl⟩] at e
  cases e

theorem prefixS_iff {f} : prefixS f = true ↔
    f = S ∨ (∃ a, f = S ◇ var a) ∨ ∃ a b, a ≠ b ∧ f = S ◇ var a ◇ var b := by
  constructor
  · unfold prefixS
    split
    · exact fun _ => .inl rfl
    · exact fun _ => .inr (.inl ⟨_, rfl⟩)
    · intro h; exact .inr (.inr ⟨_, _, by simpa using h, rfl⟩)
    · intro h; cases h
  · rintro (rfl | ⟨_,rfl⟩ | ⟨a,b,ab,rfl⟩)
    · rfl
    · rfl
    · simp [prefixS, ab]

theorem uniform_exact {f x} : Hit uniform f x ↔ occ x f = false ∧
    (f = S ∨ (∃ a, f = S ◇ var a) ∨ ∃ a b, a ≠ b ∧ f = S ◇ var a ◇ var b) := by
  rw [← prefixS_iff]
  constructor
  · rintro ⟨hx,h⟩
    rw [uniform] at h
    split at h
    · next p => exact ⟨hx,p.1⟩
    · exact (plain_no_hit hx h).elim
  · rintro ⟨hx,h⟩
    exact ⟨hx, by rw [uniform, if_pos ⟨h,hx,rfl⟩]⟩

theorem uniform_not_one : ¬ OneName uniform := by
  intro h
  obtain ⟨x,hx⟩ := h K
  have p := (uniform_exact.mp hx).2
  have e : prefixS K = true := prefixS_iff.mpr p
  cases e

/-- An injective relabelling of variables. Surjectivity is not required. -/
abbrev Renames (r : Nat → Nat) := ∀ ⦃i j⦄, r i = r j → i = j

def relabel (r : Nat → Nat) (t : Term) := inst (fun i => var (r i)) t

variable {r : Nat → Nat}

theorem occ_relabel (hr : Renames r) (x : Nat) (t : Term) :
    occ (r x) (relabel r t) = occ x t := by
  unfold relabel
  induction t with
  | var i =>
    by_cases h : x = i
    · simp [inst, occ, h]
    · exact (distinctAtoms (show r x ≠ r i from fun e => h (hr e))).trans (distinctAtoms h).symm
  | app a b ia ib => rw [inst, occ, ia, ib, occ]
  | _ => rfl

theorem block_relabel (hr : Renames r) (x : Nat) (t : Term) :
    block (r x) (relabel r t) = relabel r (block x t) := by
  have fresh : occ (r x) (relabel r (block x t)) = false := by
    rw [occ_relabel hr, occ_block]; simp
  have e : protect (fun i => var (r i)) x (r x) = (fun i => var (r i)) := by
    funext i
    by_cases h : x = i <;> simp [protect,h]
  have p := block_inst (σ := fun i => var (r i)) (x := x) (a := t) (z := r x) fresh
  rw [e] at p
  exact p

theorem prefix_relabel (hr : Renames r) (f : Term) : prefixS (relabel r f) = prefixS f := by
  cases f with
  | app l u =>
    cases l with
    | app m n =>
      cases m <;> try rfl
      case S =>
        cases n <;> try rfl
        case var a =>
          cases u <;> try rfl
          case var b =>
            by_cases h : a = b
            · simp [relabel, inst, prefixS, h]
            · change (!(r a == r b)) = (!(a == b))
              rw [distinctAtoms h, distinctAtoms (show r a ≠ r b from fun e => h (hr e))]
    | S => cases u <;> rfl
    | _ => rfl
  | _ => rfl

theorem uniform_relabel (hr : Renames r) (x : Nat) (t : Term) :
    uniform (r x) (relabel r t) = relabel r (uniform x t) := by
  cases t with
  | app f a =>
    have e : relabel r a = var (r x) ↔ a = var x := by
      cases a <;> simp [relabel, inst]
      exact ⟨fun h => hr h, congrArg r⟩
    change uniform (r x) (relabel r f ◇ relabel r a) = _
    rw [uniform, uniform, prefix_relabel hr, occ_relabel hr]
    simp only [e]
    split
    · rfl
    · exact block_relabel hr x (f ◇ a)
  | _ => exact block_relabel hr x _

end Strong.JoinCriterion
