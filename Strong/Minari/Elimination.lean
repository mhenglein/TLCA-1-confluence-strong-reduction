import Strong.Minari.Inversion
import Strong.Minari.Factor

namespace Strong.Minari
open Term

/-- Minari's multiple-hole replacement property (Lemma 3.4.1). -/
def Moves (t s : Term) : Prop :=
  ∀ {a b r}, Plug t s a b → Analytic b r → Analytic a r

/-- It suffices to handle replacement at the head of a nonempty list of arguments. -/
def Applied (t s : Term) : Prop :=
  ∀ {a b r}, Adjust t s a b → Analytic b r → Analytic a r

theorem Applied.direct {t s r} (h : Applied t s) (p : Analytic s r) : Analytic t r := by
  obtain ⟨z, f⟩ := existsFresh (t ◇ r)
  simp [occ] at f
  exact Analytic.ext f.1 f.2 (h (.hit (var z)) (p.app ⟨_, .refl _⟩))

theorem Plug.lift {t s a b} (p : Plug t s a b) (h : Analytic t s) : Analytic a b := by
  induction p with
  | fixed => exact ⟨_, .refl _⟩
  | hole => exact h
  | app _ _ ih ig => exact ih.app ig

/-- One induction treats introduction, inversion and extensionality uniformly.
The only call on a changed derivation is below Ext, which lowers the budget. -/
theorem Applied.moves {t s} (h : Applied t s) : Moves t s := by
  have aux (N : Nat) : ∀ {n a b r}, n ≤ N → Plug t s a b → J n b r → Analytic a r := by
    induction N using Nat.strongRecOn with
    | ind N smaller =>
      intro n a b r le p d
      induction d generalizing a with
      | refl => exact p.lift (h.direct ⟨_, .refl _⟩)
      | app d e id ie =>
        rcases p.split with ⟨rfl, eq⟩ | ⟨a₁, a₂, rfl, p₁, p₂⟩
        · exact h.direct (eq.symm ▸ (show Analytic _ _ from ⟨_, .app d e⟩))
        · exact (id (by omega) p₁).app (ie (by omega) p₂)
      | left q d ih =>
        rcases q.factor p with ⟨rfl, eq⟩ | ⟨l, k, adj, red, rest⟩
        · exact h.direct (eq.symm ▸ (show Analytic _ _ from ⟨_, .left q d⟩))
        · exact h adj ((ih (by omega) rest).left red)
      | right _ q ih => exact (ih (by omega) p).right q
      | @ext x m b r hb hr q _ =>
        obtain ⟨z, f⟩ := existsFresh (a ◇ r)
        simp [occ] at f
        exact Analytic.ext f.1 f.2
          (smaller m (by omega) (Nat.le_refl _) (.app p (.fixed (var z)))
            (J.apply hb hr q (var z)))
  intro a b r p d
  obtain ⟨n, j⟩ := d
  exact aux n (Nat.le_refl _) p j

theorem Head.forward {t s} (h : Head t s) : Moves t s := by
  apply Applied.moves
  intro a b r p d
  have q : a = b ∨ Head a b := by
    clear d
    induction p with
    | fixed => exact .inl rfl
    | hit => exact .inr (.app h)
    | push _ ih =>
      rcases ih with e | g
      · rw [e]; exact .inl rfl
      · exact .inr (.app g)
  rcases q with rfl | g
  · exact d
  · exact d.left g

theorem Head.backward {t s} (h : Head t s) : Moves s t := by
  apply Applied.moves
  intro a b r p d
  have q : a = b ∨ Head b a := by
    clear d
    induction p with
    | fixed => exact .inl rfl
    | hit => exact .inr (.app h)
    | push _ ih =>
      rcases ih with e | g
      · rw [e]; exact .inl rfl
      · exact .inr (.app g)
  rcases q with rfl | g
  · exact d
  · exact invert g d

theorem Plug.factor {a b c d t s u v} (p : Plug t s u v) (w : Term)
    (h : Plug a b t w) (g : Plug c d w s) :
    ∃ m, Plug a b u m ∧ Plug c d m v := by
  induction p with
  | fixed => exact ⟨_, .fixed _, .fixed _⟩
  | hole => exact ⟨_, h, g⟩
  | app _ _ ih ig =>
    obtain ⟨_, p, q⟩ := ih
    obtain ⟨_, r, l⟩ := ig
    exact ⟨_, .app p r, .app q l⟩

theorem Moves.trans {a b c} (h : Moves a b) (g : Moves b c) : Moves a c := by
  intro u v r p d
  obtain ⟨_, pu, pv⟩ := p.factor b .hole .hole
  exact h pu (g pv d)

theorem Moves.app {a b c d} (h : Moves a b) (g : Moves c d) : Moves (a ◇ c) (b ◇ d) := by
  intro u v r p j
  obtain ⟨_, pu, pv⟩ := p.factor (b ◇ c) (Plug.app .hole (.fixed _)) (Plug.app (.fixed _) .hole)
  exact h pu (g pv j)

theorem Moves.refl (t : Term) : Moves t t := by
  intro u v r p j
  have e : u = v := by
    clear j
    induction p with
    | fixed | hole => rfl
    | app _ _ ih ig => rw [ih, ig]
  exact e.symm ▸ j

theorem Moves.ext {a b} (f : ∀ t, Moves (a ◇ t) (b ◇ t)) : Moves a b := by
  apply Applied.moves
  intro u v r p j
  have q : u = v ∨ ∃ t, Plug (a ◇ t) (b ◇ t) u v := by
    clear j
    induction p with
    | fixed => exact .inl rfl
    | hit t => exact .inr ⟨t, .hole⟩
    | push _ ih =>
      rcases ih with e | ⟨t, g⟩
      · rw [e]; exact .inl rfl
      · exact .inr ⟨t, .app g (.fixed _)⟩
  rcases q with rfl | ⟨t, g⟩
  · exact j
  · exact f t g j

theorem budget_moves (N : Nat) : ∀ {n a b}, n ≤ N → J n a b → Moves a b := by
  induction N using Nat.strongRecOn with
  | ind N lower =>
    intro n a b le d
    induction d with
    | refl => exact Moves.refl _
    | app _ _ ih ig => exact Moves.app (ih (by omega)) (ig (by omega))
    | left h _ ih => exact Moves.trans h.forward (ih (by omega))
    | right _ h ih => exact Moves.trans (ih (by omega)) h.backward
    | @ext x n a b ha hb q _ =>
      exact Moves.ext (fun t => lower n (by omega) (Nat.le_refl _) (J.apply ha hb q t))

theorem replacement {t s} (h : Analytic t s) : Moves t s := by
  obtain ⟨n, p⟩ := h
  exact budget_moves n (Nat.le_refl _) p

theorem cut {a b c} (h : Analytic a b) (g : Analytic b c) : Analytic a c :=
  replacement h .hole g

end Strong.Minari
