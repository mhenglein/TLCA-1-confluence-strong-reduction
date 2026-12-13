import Strong.David.Code

namespace Strong.David
open Term

/-- A complete choice of marks. An abstraction is reduced as a unit.
The last two rules finish a substitution or discharge an eta mark. -/
inductive Dev : Term → Term → Prop where
  | v (i : Nat) : Dev (var i) (var i)
  | app {a a' b b'} : Dev a a' → Dev b b' → Dev (a ◇ b) (a' ◇ b')
  | abs (x : Nat) {a a'} : Dev a a' → Dev (block x a) (block x a')
  | beta (x : Nat) {a a' b b'} : Dev a a' → Dev b b' →
      Dev (block x a ◇ b) (subst x b' a')
  | eta (x : Nat) {a a'} : occ x a = false → Dev a a' →
      Dev (block x (a ◇ var x)) a'

theorem Pure.refl {a} (p : Pure a) : Dev a a := by
  obtain ⟨_, h⟩ := p
  induction h with
  | v => exact .v _
  | app _ _ ia ib => exact .app ia ib
  | abs x _ ih => exact .abs x ih

theorem Dev.source {a b} (d : Dev a b) : Pure a := by
  induction d with
  | v => exact .v _
  | app _ _ ia ib => exact .app ia ib
  | abs x _ ih => exact .abs x ih
  | beta x _ _ ia ib => exact .app (.abs x ia) ib
  | eta x _ _ ih => exact .abs x (.app ih (.v x))

theorem Dev.target {a b} (d : Dev a b) : Pure b := by
  induction d with
  | v => exact .v _
  | app _ _ ia ib => exact .app ia ib
  | abs x _ ih => exact .abs x ih
  | beta x _ _ ia ib => exact .sub x ia ib
  | eta _ _ _ ih => exact ih

theorem block_eta {x a} (h : occ x a = false) :
    block x (a ◇ var x) = S ◇ (K ◇ a) ◇ I := by
  simp [block, occ, block_fresh h]

theorem dev_protect {σ τ : Nat → Term} (h : ∀ i, Dev (σ i) (τ i)) (x z : Nat) :
    ∀ i, Dev (protect σ x z i) (protect τ x z i) := by
  intro i; unfold protect; split
  · exact .v _
  · exact h i

theorem Dev.map {a b} (d : Dev a b) {σ τ : Nat → Term} (h : ∀ i, Dev (σ i) (τ i)) :
    Dev (inst σ a) (inst τ b) := by
  induction d generalizing σ τ with
  | v => exact h _
  | app _ _ ia ib => exact .app (ia h) (ib h)
  | @abs x a b _ ih =>
    obtain ⟨z, e, f⟩ := two_fresh (inst σ (block x a)) (inst τ (block x b))
    rw [← block_inst e, ← block_inst f]
    exact .abs z (ih (dev_protect h x z))
  | @beta x a a' b b' _ _ ia ib =>
    obtain ⟨z, e, f⟩ := two_fresh (inst σ (block x a)) (inst τ (block x a'))
    rw [inst, ← block_inst e, ← run_block, inst_run τ _ (block_shape x a'),
        ← block_inst f, run_block]
    exact .beta z (ia (dev_protect h x z)) (ib h)
  | @eta x a a' f _ ih =>
    let z := bound (inst σ a)
    have e : occ z (inst σ a) = false := occ_bound (Nat.le_refl _)
    rw [block_eta f]
    change Dev (S ◇ (K ◇ inst σ a) ◇ I) _
    rw [← block_eta e]
    exact .eta z e (ih h)

theorem Dev.sub {a b u v} (d : Dev a b) (x : Nat) (g : Dev u v) :
    Dev (subst x u a) (subst x v b) := by
  rw [← inst_one, ← inst_one]
  apply d.map
  intro i; unfold one; split
  · exact g
  · exact .v _

theorem run_fresh {a u z} (s : Shape a) (ha : occ z a = false) (hu : occ z u = false) :
    occ z (run u a) = false := by
  induction s with
  | i => exact hu
  | k => simpa [occ, run] using ha
  | s _ _ ia ib =>
    simp [occ] at ha
    simp [run, occ, ia ha.1, ib ha.2]

theorem Dev.fresh {a b z} (d : Dev a b) (h : occ z a = false) : occ z b = false := by
  induction d with
  | v => exact h
  | app _ _ ia ib => simp [occ] at h; simp [occ, ia h.1, ib h.2]
  | abs x _ ih =>
    rw [occ_block] at h ⊢
    cases e : z == x
    · simp [e] at h; simp [ih h]
    · simp
  | @beta x a a' b b' _ _ ia ib =>
    simp [occ] at h
    rw [← run_block]
    apply run_fresh (block_shape x _) _ (ib h.2)
    rw [occ_block] at *
    cases e : z == x
    · simp [e] at h; simp [ia h.1]
    · simp
  | eta x f _ ih => rw [block_eta f] at h; apply ih; simpa [occ] using h

/-- A development on marked terms gives directed strong reductions after readback. -/
theorem Dev.project {a b} (d : Dev a b) :
    ∃ u v, Code a u ∧ Code b v ∧ Red u v := by
  induction d with
  | v => exact ⟨_, _, .v _, .v _, .refl⟩
  | app _ _ ia ib =>
    obtain ⟨_, _, p, q, r⟩ := ia
    obtain ⟨_, _, s, t, u⟩ := ib
    exact ⟨_, _, .app p s, .app q t, Red.app r u⟩
  | abs x _ ih =>
    obtain ⟨_, _, p, q, r⟩ := ih
    exact ⟨_, _, .abs x p, .abs x q, Red.abs x r⟩
  | beta x _ _ ia ib =>
    obtain ⟨_, _, p, q, r⟩ := ia
    obtain ⟨_, _, s, t, u⟩ := ib
    exact ⟨_, _, .app (.abs x p) s, q.sub x t, (Red.app (Red.abs x r) u).trans (br_beta ..)⟩
  | eta x f _ ih =>
    obtain ⟨a, b, p, q, r⟩ := ih
    have h : occ x a = false := (p.occ_eq x).symm.trans f
    exact ⟨_, _, .abs x (.app p (.v x)), q, by rwa [br_eta h]⟩

end Strong.David
