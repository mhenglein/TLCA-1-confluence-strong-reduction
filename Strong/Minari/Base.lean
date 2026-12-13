import Strong.Basic

namespace Strong.Minari

open Strong Term

/-! The head equations used by Minari's analytic calculus.  Eta is handled by
    the extensionality rule and is intentionally absent here. -/

inductive Head : Term → Term → Prop where
  | i {a} : Head (I ◇ a) a
  | k {a b} : Head (K ◇ a ◇ b) a
  | s {a b c} : Head (S ◇ a ◇ b ◇ c) (a ◇ c ◇ (b ◇ c))
  | app {a b c} : Head a b → Head (a ◇ c) (b ◇ c)

theorem head_red {a b : Term} : Head a b → Red a b
  | .i => .single .i
  | .k => .single .k
  | .s => .single .s
  | .app h => Red.left (head_red h)

/-! Bracket-free instantiation of variables. -/

def inst (σ : Nat → Term) : Term → Term
  | var x => σ x
  | I => I
  | K => K
  | S => S
  | a ◇ b => inst σ a ◇ inst σ b

@[simp] theorem inst_var (σ : Nat → Term) (x : Nat) : inst σ (var x) = σ x := rfl
@[simp] theorem inst_I (σ : Nat → Term) : inst σ I = I := rfl
@[simp] theorem inst_K (σ : Nat → Term) : inst σ K = K := rfl
@[simp] theorem inst_S (σ : Nat → Term) : inst σ S = S := rfl
@[simp] theorem inst_app (σ : Nat → Term) (a b : Term) :
    inst σ (a ◇ b) = inst σ a ◇ inst σ b := rfl

def override (σ : Nat → Term) (x : Nat) (u : Term) (i : Nat) : Term :=
  if i = x then u else σ i

theorem inst_override_of_occ {σ : Nat → Term} {x : Nat} {u t : Term}
    (h : occ x t = false) : inst (override σ x u) t = inst σ t := by
  induction t with
  | var y =>
      simp [occ] at h
      have h' : y ≠ x := by
        intro e
        exact h e.symm
      simp [inst, override, h']
  | I => rfl
  | K => rfl
  | S => rfl
  | app a b ia ib =>
      simp [occ] at h
      simp [inst, ia h.1, ib h.2]

theorem Head.inst (σ : Nat → Term) {a b : Term} :
    Head a b → Head (inst σ a) (inst σ b)
  | .i => .i
  | .k => .k
  | .s => .s
  | .app h => .app (Head.inst σ h)

/-! `J n a b` is the tau-free analytic relation.  Application adds budgets,
    while left/right introduction and extensionality spend one unit. -/

inductive J : Nat → Term → Term → Prop where
  | refl (t : Term) : J 0 t t
  | app {n m : Nat} {a a' b b' : Term} :
      J n a a' → J m b b' → J (n + m) (a ◇ b) (a' ◇ b')
  | left {n : Nat} {a b c : Term} :
      Head a b → J n b c → J (n + 1) a c
  | right {n : Nat} {a b c : Term} :
      J n c b → Head a b → J (n + 1) c a
  | ext {x : Nat} {n : Nat} {a b : Term} (ha : occ x a = false)
      (hb : occ x b = false) :
      J n (a ◇ var x) (b ◇ var x) → J (n + 1) a b

theorem J.symm {n : Nat} {a b : Term} : J n a b → J n b a
  | .refl t => .refl t
  | .app h₁ h₂ => .app (J.symm h₁) (J.symm h₂)
  | .left h q => .right (J.symm q) h
  | .right q h => .left h (J.symm q)
  | @J.ext _ n a b ha hb q => .ext hb ha (J.symm q)

theorem J.inst {n : Nat} {a b : Term} (h : J n a b) (σ : Nat → Term) :
    J n (inst σ a) (inst σ b) := by
  induction h generalizing σ
  case refl t => exact .refl _
  case app n m a a' b b' h₁ h₂ ih₁ ih₂ =>
    exact .app (ih₁ σ) (ih₂ σ)
  case left n a b c hh q ih =>
    exact .left (Head.inst σ hh) (ih σ)
  case right n a b c q hh ih =>
    exact .right (ih σ) (Head.inst σ hh)
  case ext x n a b ha hb q ih =>
      let y := max (bound (Strong.Minari.inst σ a)) (bound (Strong.Minari.inst σ b))
      let σ' := override σ x (var y)
      have hya : occ y (Strong.Minari.inst σ a) = false := by
        apply occ_bound
        exact Nat.le_max_left _ _
      have hyb : occ y (Strong.Minari.inst σ b) = false := by
        apply occ_bound
        exact Nat.le_max_right _ _
      have hq := ih σ'
      have hq' : J n (Strong.Minari.inst σ a ◇ var y)
          (Strong.Minari.inst σ b ◇ var y) := by
        simpa [Strong.Minari.inst, override, σ', inst_override_of_occ ha,
          inst_override_of_occ hb] using hq
      exact .ext hya hyb hq'

abbrev Join (a b : Term) : Prop := ∃ d, Red a d ∧ Red b d

theorem J.extract {n : Nat} {a b : Term} : J n a b → Join a b
  | .refl t => ⟨t, .refl, .refl⟩
  | .app h₁ h₂ => by
      obtain ⟨d₁, ha, ha'⟩ := J.extract h₁
      obtain ⟨d₂, hb, hb'⟩ := J.extract h₂
      exact ⟨d₁ ◇ d₂, Red.app ha hb, Red.app ha' hb'⟩
  | .left h q => by
      obtain ⟨d, hb, hc⟩ := J.extract q
      exact ⟨d, (head_red h).trans hb, hc⟩
  | .right q h => by
      obtain ⟨d, hc, hb⟩ := J.extract q
      exact ⟨d, hc, (head_red h).trans hb⟩
  | @J.ext x n a b ha hb q => by
      obtain ⟨d, h₁, h₂⟩ := J.extract q
      refine ⟨br x d, ?_, ?_⟩
      · simpa only [br_eta ha] using (Red.abs x h₁)
      · simpa only [br_eta hb] using (Red.abs x h₂)

/-! A term-level parallel substitution fact.  It is the `refl` instance of
    the full parallel-substitution lemma and is used in the head cases. -/

theorem termPar (σ τ : Nat → Term)
    (H : ∀ i, ∃ m, J m (σ i) (τ i)) :
    ∀ t, ∃ k, J k (inst σ t) (inst τ t)
  | var i => H i
  | I => ⟨0, .refl _⟩
  | K => ⟨0, .refl _⟩
  | S => ⟨0, .refl _⟩
  | a ◇ b => by
      obtain ⟨n, h₁⟩ := termPar σ τ H a
      obtain ⟨m, h₂⟩ := termPar σ τ H b
      exact ⟨n + m, .app h₁ h₂⟩

theorem overridePoint (σ τ : Nat → Term) (x y : Nat)
    (H : ∀ i, ∃ m, J m (σ i) (τ i)) :
    ∀ i, ∃ m, J m (override σ x (var y) i) (override τ x (var y) i) := by
  intro i
  by_cases h : i = x
  · subst i
    have q : J 0 (var y) (var y) := .refl _
    simpa [override] using (show ∃ m, J m (var y) (var y) from ⟨0, q⟩)
  · simpa [override, h] using H i

theorem inst_id (t : Term) : Strong.Minari.inst (fun i => var i) t = t := by
  induction t with
  | var i => rfl
  | I => rfl
  | K => rfl
  | S => rfl
  | app a b ia ib => simp [ia, ib]

/-! Minari's parallel-substitution lemma.  The extensionality case changes
    the bound variable to a fresh `y` in both substitutions before applying
    the induction hypothesis. -/

theorem J.parSubst {n : Nat} {a b : Term} (h : J n a b)
    (σ τ : Nat → Term)
    (H : ∀ i, ∃ m, J m (σ i) (τ i)) :
    ∃ k, J k (Strong.Minari.inst σ a) (Strong.Minari.inst τ b) := by
  induction h generalizing σ τ
  case refl t => exact termPar σ τ H t
  case app n m a a' b b' h₁ h₂ ih₁ ih₂ =>
      obtain ⟨n, q₁⟩ := ih₁ σ τ H
      obtain ⟨m, q₂⟩ := ih₂ σ τ H
      exact ⟨n + m, .app q₁ q₂⟩
  case left n a b c hh q ih =>
      obtain ⟨m, q'⟩ := ih σ τ H
      exact ⟨m + 1, .left (Head.inst σ hh) q'⟩
  case right n a b c q hh ih =>
      obtain ⟨m, q'⟩ := ih σ τ H
      exact ⟨m + 1, .right q' (Head.inst τ hh)⟩
  case ext x n a b ha hb q ih =>
      let y := max (bound (Strong.Minari.inst σ a)) (bound (Strong.Minari.inst τ b))
      let σ' := override σ x (var y)
      let τ' := override τ x (var y)
      have hya : occ y (Strong.Minari.inst σ a) = false := by
        apply occ_bound
        exact Nat.le_max_left _ _
      have hyb : occ y (Strong.Minari.inst τ b) = false := by
        apply occ_bound
        exact Nat.le_max_right _ _
      have H' := overridePoint σ τ x y H
      obtain ⟨m, q'⟩ := ih σ' τ' H'
      have q'' : J m (Strong.Minari.inst σ a ◇ var y)
          (Strong.Minari.inst τ b ◇ var y) := by
        simpa [Strong.Minari.inst, override, σ', τ',
          inst_override_of_occ ha,
          inst_override_of_occ hb] using q'
      exact ⟨m + 1, .ext hya hyb q''⟩

theorem J.apply {n : Nat} {a b : Term} (ha : occ x a = false)
    (hb : occ x b = false) (h : J n (a ◇ var x) (b ◇ var x))
    (u : Term) : J n (a ◇ u) (b ◇ u) := by
  let ι : Nat → Term := fun i => var i
  let ι' := override ι x u
  have q := J.inst h ι'
  simpa [Strong.Minari.inst, override, ι, ι', inst_id,
    inst_override_of_occ ha, inst_override_of_occ hb] using q

abbrev Analytic (a b : Term) : Prop := ∃ n, J n a b

theorem analytic_symm {a b : Term} : Analytic a b → Analytic b a
  | ⟨n, h⟩ => ⟨n, J.symm h⟩

end Strong.Minari
