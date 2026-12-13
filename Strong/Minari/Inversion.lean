import Strong.Minari.Base

namespace Strong.Minari
open Term

theorem Analytic.app {a b c d} (h : Analytic a b) (g : Analytic c d) :
    Analytic (a ◇ c) (b ◇ d) := by
  obtain ⟨_, p⟩ := h
  obtain ⟨_, q⟩ := g
  exact ⟨_, .app p q⟩

theorem Analytic.right {a b c} (h : Analytic a b) (g : Head c b) : Analytic a c := by
  obtain ⟨_, p⟩ := h
  exact ⟨_, .right p g⟩

theorem Analytic.left {a b c} (h : Analytic b c) (g : Head a b) : Analytic a c := by
  obtain ⟨_, p⟩ := h
  exact ⟨_, .left g p⟩

theorem Analytic.ext {x a b} (ha : occ x a = false) (hb : occ x b = false)
    (h : Analytic (a ◇ var x) (b ◇ var x)) : Analytic a b := by
  obtain ⟨_, p⟩ := h
  exact ⟨_, .ext ha hb p⟩

def atVar (z : Nat) (u : Term) := inst (override var z u)

@[simp] theorem atVar_app (z u a b) : atVar z u (a ◇ b) = atVar z u a ◇ atVar z u b := rfl
@[simp] theorem atVar_self (z u) : atVar z u (var z) = u := by simp [atVar, override]
theorem atVar_fresh {z a} (u : Term) (h : occ z a = false) : atVar z u a = a := by
  unfold atVar
  rw [inst_override_of_occ h, inst_id]

theorem Analytic.sub {a b m t s} (h : Analytic a b) (z : Nat) (g : J m t s) :
    Analytic (atVar z t a) (atVar z s b) := by
  obtain ⟨_, p⟩ := h
  refine p.parSubst _ _ ?_
  intro i
  unfold override
  split
  · exact ⟨_, g⟩
  · exact ⟨_, .refl _⟩

theorem existsFresh (a : Term) : ∃ z, occ z a = false := ⟨bound a, occ_bound (Nat.le_refl _)⟩

theorem noK1 {a b} : ¬ Head (K ◇ a) b := by
  intro h
  cases h with
  | app f => cases f

theorem noS1 {a b} : ¬ Head (S ◇ a) b := by
  intro h
  cases h with
  | app f => cases f

theorem noS2 {a b c} : ¬ Head (S ◇ a ◇ b) c := by
  intro h
  cases h with
  | app f => exact noS1 f

theorem Head.unique {a b c} (h : Head a b) (g : Head a c) : b = c := by
  induction h generalizing c with
  | i => cases g with
    | i => rfl
    | app f => cases f
  | k => cases g with
    | k => rfl
    | app f => exact (noK1 f).elim
  | s => cases g with
    | s => rfl
    | app f => exact (noS2 f).elim
  | app f ih => cases g with
    | i => cases f
    | k => exact (noK1 f).elim
    | s => exact (noS2 f).elim
    | app g => rw [ih g]

/-- Head inversion below a strict proof budget. Only introductions and Ext cost one. -/
def Lower (N : Nat) := ∀ {n a b c}, n < N → Head a b → J n a c → Analytic b c

theorem invI {N n m f a a'} (ih : Lower N) (le : n + m ≤ N)
    (d : J n I f) (p : J m a a') : Analytic a (f ◇ a') := by
  cases d with
  | refl => exact ⟨_, .right p .i⟩
  | left h _ => cases h
  | right q h => exact (ih (by omega) .i (.app q p)).right (.app h)
  | @ext x n _ f hx hy q =>
    have r := ih (show n < N by omega) .i q
    simpa only [atVar_app, atVar_self, atVar_fresh _ hy] using r.sub x p

theorem invK₀ {N n m k f a a' b b'} (ih : Lower N) (le : n + m + k ≤ N)
    (d : J n K f) (p : J m a a') (q : J k b b') : Analytic a (f ◇ a' ◇ b') := by
  cases d with
  | refl => exact ⟨_, .right p .k⟩
  | left h _ => cases h
  | right r h => exact (ih (by omega) .k (.app (.app r p) q)).right (.app (.app h))
  | @ext x n _ f hx hy r =>
    obtain ⟨z, hf⟩ := existsFresh (f ◇ b')
    simp [occ] at hf
    have u := ih (show n + k < N by omega) .k (.app (J.apply hx hy r (var z)) q)
    simpa only [atVar_app, atVar_self, atVar_fresh _ hf.1, atVar_fresh _ hf.2] using u.sub z p

theorem invK₁ {N n k f a b b'} (ih : Lower N) (le : n + k ≤ N)
    (d : J n (K ◇ a) f) (q : J k b b') : Analytic a (f ◇ b') := by
  cases d with
  | refl => exact ⟨_, .right (.refl _) .k⟩
  | app h p => exact invK₀ ih le h p q
  | left h _ => exact (noK1 h).elim
  | right r h => exact (ih (by omega) .k (.app r q)).right (.app h)
  | @ext x n _ f hx hy r =>
    have u := ih (show n < N by omega) .k r
    simp [occ] at hx
    simpa only [atVar_app, atVar_self, atVar_fresh _ hx, atVar_fresh _ hy] using u.sub x q

theorem invS₀ {N n m k l f a a' b b' c c'} (ih : Lower N) (le : n + m + k + l ≤ N)
    (d : J n S f) (p : J m a a') (q : J k b b') (r : J l c c') :
    Analytic (a ◇ c ◇ (b ◇ c)) (f ◇ a' ◇ b' ◇ c') := by
  cases d with
  | refl => exact ⟨_, .right (.app (.app p r) (.app q r)) .s⟩
  | left h _ => cases h
  | right e h =>
    exact (ih (by omega) .s (.app (.app (.app e p) q) r)).right (.app (.app (.app h)))
  | @ext x n _ f hx hy e =>
    obtain ⟨z, hf⟩ := existsFresh ((b ◇ c) ◇ (f ◇ b' ◇ c'))
    simp [occ] at hf
    have u := ih (show n + k + l < N by omega) .s (.app (.app (J.apply hx hy e (var z)) q) r)
    simpa only [atVar_app, atVar_self, atVar_fresh _ hf.1.1, atVar_fresh _ hf.1.2,
      atVar_fresh _ hf.2.1.1, atVar_fresh _ hf.2.1.2, atVar_fresh _ hf.2.2] using u.sub z p

theorem invS₁ {N n k l f a b b' c c'} (ih : Lower N) (le : n + k + l ≤ N)
    (d : J n (S ◇ a) f) (q : J k b b') (r : J l c c') :
    Analytic (a ◇ c ◇ (b ◇ c)) (f ◇ b' ◇ c') := by
  cases d with
  | refl => exact ⟨_, .right (.app (.app (.refl _) r) (.app q r)) .s⟩
  | app h p => exact invS₀ ih le h p q r
  | left h _ => exact (noS1 h).elim
  | right e h => exact (ih (by omega) .s (.app (.app e q) r)).right (.app (.app h))
  | @ext x n _ f hx hy e =>
    obtain ⟨z, hf⟩ := existsFresh ((a ◇ c) ◇ (f ◇ c'))
    simp [occ] at hf
    have u := ih (show n + l < N by omega) .s (.app (J.apply hx hy e (var z)) r)
    simpa only [atVar_app, atVar_self, atVar_fresh _ hf.1.1, atVar_fresh _ hf.1.2,
      atVar_fresh _ hf.2.1, atVar_fresh _ hf.2.2] using u.sub z q

theorem invS₂ {N n l f a b c c'} (ih : Lower N) (le : n + l ≤ N)
    (d : J n (S ◇ a ◇ b) f) (r : J l c c') :
    Analytic (a ◇ c ◇ (b ◇ c)) (f ◇ c') := by
  cases d with
  | refl => exact ⟨_, .right (.app (.app (.refl _) r) (.app (.refl _) r)) .s⟩
  | app h q => exact invS₁ ih le h q r
  | left h _ => exact (noS2 h).elim
  | right e h => exact (ih (by omega) .s (.app e r)).right (.app h)
  | @ext x n _ f hx hy e =>
    have u := ih (show n < N by omega) .s e
    simp [occ] at hx
    simpa only [atVar_app, atVar_self, atVar_fresh _ hx.1, atVar_fresh _ hx.2,
      atVar_fresh _ hy] using u.sub x r

theorem invBudget (N : Nat) :
    ∀ {n a b c}, n ≤ N → Head a b → J n a c → Analytic b c := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    have lower : Lower N := fun {m _ _ _} h => ih m h (Nat.le_refl m)
    intro n a b c le h d
    induction d generalizing b with
    | refl => exact ⟨_, .right (.refl _) h⟩
    | app f g ihf _ =>
      cases h with
      | i => exact invI lower le f g
      | k => exact invK₁ lower le f g
      | s => exact invS₂ lower le f g
      | app r => exact (ihf (by omega) r).app ⟨_, g⟩
    | left p q _ => rw [h.unique p]; exact ⟨_, q⟩
    | right _ p i => exact (i (by omega) h).right p
    | @ext x m a c ha hc q _ =>
      obtain ⟨z, hf⟩ := existsFresh (b ◇ c)
      simp [occ] at hf
      have ht := lower (show m < N by omega) (.app h) (J.apply ha hc q (var z))
      exact Analytic.ext hf.1 hf.2 ht

theorem invert {a b c} (h : Head a b) (d : Analytic a c) : Analytic b c := by
  obtain ⟨n, q⟩ := d
  exact invBudget n (Nat.le_refl _) h q

end Strong.Minari
