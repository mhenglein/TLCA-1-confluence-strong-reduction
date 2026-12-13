import Strong.David.Substitution

namespace Strong.David
open Term

/-- The first term carries intact abstraction marks. The second is its optimized readback. -/
inductive Code : Term → Term → Prop where
  | v (i : Nat) : Code (var i) (var i)
  | app {a b c d} : Code a b → Code c d → Code (a ◇ c) (b ◇ d)
  | abs (x : Nat) {a b} : Code a b → Code (block x a) (br x b)

def Pure (a : Term) := ∃ b, Code a b

theorem two_fresh (a b : Term) : ∃ z, occ z a = false ∧ occ z b = false :=
  ⟨max (bound a) (bound b), occ_bound (Nat.le_max_left ..), occ_bound (Nat.le_max_right ..)⟩

theorem Code.occ_eq {a b} (h : Code a b) (z : Nat) : occ z a = occ z b := by
  induction h with
  | v => rfl
  | app _ _ ia ib => simp only [occ, ia, ib]
  | abs _ _ ih => rw [occ_block, occ_br, ih]

theorem Code.map {a b} (h : Code a b) {σ τ : Nat → Term} (p : ∀ i, Code (σ i) (τ i)) :
    Code (inst σ a) (inst τ b) := by
  induction h generalizing σ τ with
  | v => exact p _
  | app _ _ ia ib => exact .app (ia p) (ib p)
  | @abs x a b _ ih =>
    obtain ⟨z, e, f⟩ := two_fresh (inst σ (block x a)) (inst τ (block x b))
    rw [← block_inst e, ← br_inst f]
    apply Code.abs
    apply ih
    intro i
    unfold protect
    split
    · exact .v _
    · exact p i

theorem Code.sub {a b u v} (h : Code a b) (x : Nat) (g : Code u v) :
    Code (subst x u a) (subst x v b) := by
  rw [← inst_one, ← inst_one]
  apply h.map
  intro i
  unfold one
  split
  · exact g
  · exact .v _

theorem Pure.v (i : Nat) : Pure (var i) := ⟨_, .v _⟩

theorem Pure.app {a b} (h : Pure a) (g : Pure b) : Pure (a ◇ b) := by
  obtain ⟨_, ha⟩ := h
  obtain ⟨_, hb⟩ := g
  exact ⟨_, .app ha hb⟩

theorem Pure.abs (x : Nat) {a} (h : Pure a) : Pure (block x a) := by
  obtain ⟨_, ha⟩ := h
  exact ⟨_, .abs x ha⟩

theorem Pure.sub {a b} (x : Nat) (h : Pure a) (g : Pure b) : Pure (subst x b a) := by
  obtain ⟨_, ha⟩ := h
  obtain ⟨_, hb⟩ := g
  exact ⟨_, ha.sub x hb⟩

theorem Pure.neK {a} (h : Pure a) : a ≠ K := by
  obtain ⟨_, c⟩ := h
  intro e
  cases c <;> try cases e
  next x a _ _ => have q : Shape K := e ▸ block_shape x a; cases q

theorem Pure.neS {a} (h : Pure a) : a ≠ S := by
  obtain ⟨_, c⟩ := h
  intro e
  cases c <;> try cases e
  next x a _ _ => have q : Shape S := e ▸ block_shape x a; cases q

theorem Pure.neS1 {a} (h : Pure a) (u : Term) : a ≠ S ◇ u := by
  obtain ⟨_, c⟩ := h
  intro e
  cases c with
  | v => cases e
  | app ht _ => cases e; exact Pure.neS ⟨_, ht⟩ rfl
  | @abs x t _ h =>
    have q := block_shape x t
    rw [e] at q
    cases q

theorem Pure.noShapeApp {a} (h : Pure a) (b : Term) : ¬ Shape (a ◇ b) := by
  intro f
  cases f with
  | k => exact h.neK rfl
  | s => exact h.neS1 _ rfl

theorem Code.unique {a b c} (h : Code a b) (g : Code a c) : b = c := by
  induction h generalizing c with
  | v i =>
    generalize e : var i = a at g
    cases g <;> try cases e
    · rfl
    · next x a _ _ => exact (shape_noVar (e.symm ▸ block_shape x a)).elim
  | @app a b u v h₁ h₂ ih₁ ih₂ =>
    generalize e : a ◇ u = t at g
    cases g with
    | v => cases e
    | app g₁ g₂ => cases e; rw [ih₁ g₁, ih₂ g₂]
    | abs x g =>
      exact (Pure.noShapeApp ⟨b, h₁⟩ u (e.symm ▸ block_shape x _)).elim
  | @abs x t u h ih =>
    generalize e : block x t = a at g
    have s := block_shape x t
    rw [e] at s
    cases g with
    | v => exact (shape_noVar s).elim
    | app g₁ _ => exact (Pure.noShapeApp ⟨_, g₁⟩ _ s).elim
    | @abs y v w g =>
      have hy : occ x (block y v) = false := by rw [← e, occ_block]; simp
      have hw : occ x (block y w) = false := by rw [occ_block, ← g.occ_eq, ← occ_block]; exact hy
      have eq := block_inj (e.trans (block_open hy).symm)
      have m := g.sub y (.v x)
      rw [← eq] at m
      rw [ih m, br_open hw]

/-- Size makes opening a bracket strictly decreasing, including Bx x = I. -/
def mass : Term → Nat
  | var _ => 1
  | I => 2
  | K | S => 1
  | app a b => mass a + mass b + 1

theorem mass_block (x : Nat) (t : Term) : mass t < mass (block x t) := by
  induction t with
  | var y => rw [block]; split <;> simp [mass]
  | app a b ia ib => rw [block]; split <;> simp only [mass] <;> omega
  | _ => simp [mass, block]

end Strong.David
