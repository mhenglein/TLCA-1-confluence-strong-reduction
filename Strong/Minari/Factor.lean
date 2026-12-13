import Strong.Minari.Base

namespace Strong.Minari

open Strong Term

inductive Plug (t s : Term) : Term → Term → Prop where
  | fixed (a : Term) : Plug t s a a
  | hole : Plug t s t s
  | app {a b c d : Term} : Plug t s a b → Plug t s c d → Plug t s (a ◇ c) (b ◇ d)

inductive Adjust (t s : Term) : Term → Term → Prop where
  | fixed (a : Term) : Adjust t s a a
  | hit (b : Term) : Adjust t s (t ◇ b) (s ◇ b)
  | push {a a' b : Term} : Adjust t s a a' → Adjust t s (a ◇ b) (a' ◇ b)

theorem Plug.split {t s u a b : Term} (h : Plug t s u (a ◇ b)) :
    (u = t ∧ s = a ◇ b) ∨
      ∃ u₁ u₂, u = u₁ ◇ u₂ ∧ Plug t s u₁ a ∧ Plug t s u₂ b := by
  cases h with
  | fixed z =>
      exact Or.inr ⟨a, b, rfl, .fixed _, .fixed _⟩
  | hole =>
      exact Or.inl ⟨rfl, rfl⟩
  | app h₁ h₂ =>
      exact Or.inr ⟨_, _, rfl, h₁, h₂⟩

theorem Plug.atom_K {t s u : Term} (p : Plug t s u K) :
    (u = t ∧ s = K) ∨ u = K := by
  cases p with
  | fixed z => exact Or.inr rfl
  | hole => exact Or.inl ⟨rfl, rfl⟩

theorem Plug.atom_S {t s u : Term} (p : Plug t s u S) :
    (u = t ∧ s = S) ∨ u = S := by
  cases p with
  | fixed z => exact Or.inr rfl
  | hole => exact Or.inl ⟨rfl, rfl⟩

theorem Head.factor {t s u v v' : Term} (h : Head v v') (p : Plug t s u v) :
    (u = t ∧ s = v) ∨
      ∃ l k, Adjust t s u l ∧ Head l k ∧ Plug t s k v' := by
  induction h generalizing u
  case i a =>
      rcases Plug.split p with h | ⟨u₁, u₂, rfl, p₁, p₂⟩
      · exact Or.inl h
      · cases p₁ with
        | fixed z =>
            exact Or.inr ⟨I ◇ u₂, u₂, .fixed _, .i, p₂⟩
        | hole =>
            exact Or.inr ⟨I ◇ u₂, u₂, .hit _, .i, p₂⟩
  case k a b =>
      rcases Plug.split p with h | ⟨u₁, u₂, rfl, p₁, p₂⟩
      · exact Or.inl h
      · rcases Plug.split p₁ with h | ⟨u₁₁, u₁₂, rfl, p₁₁, p₁₂⟩
        · rcases h with ⟨rfl, rfl⟩
          exact Or.inr ⟨(K ◇ a) ◇ u₂, a, .hit _, .k, .fixed _⟩
        · rcases Plug.atom_K p₁₁ with h | rfl
          · rcases h with ⟨rfl, rfl⟩
            exact Or.inr ⟨(K ◇ u₁₂) ◇ u₂, u₁₂,
              .push (.hit _), .k, p₁₂⟩
          · exact Or.inr ⟨(K ◇ u₁₂) ◇ u₂, u₁₂,
              .fixed _, .k, p₁₂⟩
  case s a b c =>
      rcases Plug.split p with h | ⟨u₁, u₂, rfl, p₁, p₂⟩
      · exact Or.inl h
      · rcases Plug.split p₁ with h | ⟨u₁₁, u₁₂, rfl, p₁₁, p₁₂⟩
        · rcases h with ⟨rfl, rfl⟩
          have pa := Plug.app (Plug.fixed a) p₂
          have pb := Plug.app (Plug.fixed b) p₂
          exact Or.inr ⟨((S ◇ a) ◇ b) ◇ u₂,
            (a ◇ u₂) ◇ (b ◇ u₂), .hit _, .s, Plug.app pa pb⟩
        · rcases Plug.split p₁₁ with h | ⟨u₁₁₁, u₁₁₂, rfl, p₁₁₁, p₁₁₂⟩
          · rcases h with ⟨rfl, rfl⟩
            have pa := Plug.app (Plug.fixed a) p₂
            have pb := Plug.app p₁₂ p₂
            exact Or.inr ⟨((S ◇ a) ◇ u₁₂) ◇ u₂,
              (a ◇ u₂) ◇ (u₁₂ ◇ u₂), .push (.hit _), .s,
              Plug.app pa pb⟩
          · rcases Plug.atom_S p₁₁₁ with h | rfl
            · rcases h with ⟨rfl, rfl⟩
              have pa := Plug.app p₁₁₂ p₂
              have pb := Plug.app p₁₂ p₂
              exact Or.inr ⟨((S ◇ u₁₁₂) ◇ u₁₂) ◇ u₂,
                (u₁₁₂ ◇ u₂) ◇ (u₁₂ ◇ u₂),
                .push (.push (.hit _)), .s, Plug.app pa pb⟩
            · have pa := Plug.app p₁₁₂ p₂
              have pb := Plug.app p₁₂ p₂
              exact Or.inr ⟨((S ◇ u₁₁₂) ◇ u₁₂) ◇ u₂,
                (u₁₁₂ ◇ u₂) ◇ (u₁₂ ◇ u₂),
                .push (.push (.fixed _)), .s, Plug.app pa pb⟩
  case app a b c h ih =>
      rcases Plug.split p with hp | ⟨u₁, u₂, rfl, p₁, p₂⟩
      · exact Or.inl hp
      · rcases ih p₁ with hi | ⟨l, k, ha, hh, pk⟩
        · rcases hi with ⟨rfl, rfl⟩
          exact Or.inr ⟨s ◇ u₂, b ◇ u₂, .hit _, .app h,
            Plug.app (Plug.fixed b) p₂⟩
        · exact Or.inr ⟨l ◇ u₂, k ◇ u₂, .push ha, .app hh,
            Plug.app pk p₂⟩

end Strong.Minari
