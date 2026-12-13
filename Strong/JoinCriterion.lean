import Strong.Comparison

/-!
A fresh-variable criterion for confluence. This parameterizes the common-reduct
extraction in Minari (2009), Lemma 4.1. The relation used for the join may
differ from the one used to define the equations.
-/
namespace Strong.JoinCriterion
open Term

abbrev Relation := Term → Term → Prop

def Meet (R : Relation) (a b : Term) := ∃ d, Star R a d ∧ Star R b d

/-- Can one cancel a fresh argument from a pair with a common reduct? -/
def FreshTest (R : Relation) : Prop :=
  ∀ {x a b}, occ x a = false → occ x b = false →
    Meet R (a ◇ var x) (b ◇ var x) → Meet R a b

/-- One may even pick just one fresh name separately for each pair.
There is no renaming or substitution hypothesis on R. -/
def OneFresh (R : Relation) : Prop :=
  ∀ a b, ∃ x, occ x a = false ∧ occ x b = false ∧
    (Meet R (a ◇ var x) (b ◇ var x) → Meet R a b)

/-- Enough directed rules to interpret Minari's calculus except for Ext. -/
structure Basis (R : Relation) : Prop where
  head : ∀ {a b}, Minari.Head a b → Star R a b
  app : ∀ {a b c d}, Star R a b → Star R c d → Star R (a ◇ c) (b ◇ d)

section
variable {R : Relation} {a b : Term}

theorem meet_eq (h : Meet R a b) : Converts R a b := by
  obtain ⟨_, p, q⟩ := h
  exact .trans (.many p) (.rev (.many q))

theorem eq_meet (cr : Confluent R) (h : Converts R a b) : Meet R a b := by
  induction h with
  | refl => exact ⟨_, .refl, .refl⟩
  | step r => exact ⟨_, .single r, .refl⟩
  | rev _ ih =>
    obtain ⟨_, p, q⟩ := ih
    exact ⟨_, q, p⟩
  | trans _ _ i j =>
    obtain ⟨_, p, q⟩ := i
    obtain ⟨_, r, s⟩ := j
    obtain ⟨_, u, v⟩ := cr q r
    exact ⟨_, p.trans u, s.trans v⟩

theorem all_to_one (t : FreshTest R) : OneFresh R := by
  intro u v
  let x := max (bound u) (bound v)
  have p : occ x u = false := occ_bound (Nat.le_max_left ..)
  have q : occ x v = false := occ_bound (Nat.le_max_right ..)
  exact ⟨x, p, q, t p q⟩

/-- Extract after an arbitrary instantiation. At Ext we may give the
temporary variable whichever fresh name the test for this pair supplies. -/
theorem extract (base : Basis R) (test : OneFresh R) {n} (h : Minari.J n a b)
    (σ : Nat → Term) : Meet R (Minari.inst σ a) (Minari.inst σ b) := by
  induction h generalizing σ with
  | refl => exact ⟨_, .refl, .refl⟩
  | app _ _ i j =>
    obtain ⟨_, p, q⟩ := i σ
    obtain ⟨_, r, s⟩ := j σ
    exact ⟨_, base.app p r, base.app q s⟩
  | left h _ i =>
    obtain ⟨_, p, q⟩ := i σ
    exact ⟨_, (base.head (h.inst σ)).trans p, q⟩
  | right _ h i =>
    obtain ⟨_, p, q⟩ := i σ
    exact ⟨_, p, (base.head (h.inst σ)).trans q⟩
  | @ext x _ u v hu hv _ i =>
    obtain ⟨y, _, _, cancel⟩ := test (Minari.inst σ u) (Minari.inst σ v)
    apply cancel
    simpa only [Minari.inst_app, Minari.inst_var, Minari.inst_override_of_occ hu,
      Minari.inst_override_of_occ hv, Minari.override, if_true] using
      i (Minari.override σ x (var y))

theorem test_of_same (cr : Confluent R)
    (same : ∀ {u v}, Converts R u v ↔ Converts Step u v) : FreshTest R := by
  intro x u v hu hv h
  apply eq_meet cr
  apply same.mpr
  apply Minari.iff_conversion.mp
  exact Minari.Analytic.ext hu hv (Minari.iff_conversion.mpr (same.mp (meet_eq h)))

/-- For reductions sound for strong equations, the test characterizes
confluence together with completeness for those equations. -/
theorem one_criterion (base : Basis R)
    (sound : ∀ {u v}, R u v → Converts Step u v) :
    OneFresh R ↔ (Confluent R ∧ ∀ {u v}, Converts R u v ↔ Converts Step u v) := by
  have toStrong : ∀ {u v}, Converts R u v → Converts Step u v :=
    Converts.bind id sound
  constructor
  · intro test
    have joins : ∀ {u v}, Converts Step u v → Meet R u v := by
      intro u v e
      obtain ⟨_, d⟩ := Minari.iff_conversion.mpr e
      simpa only [Minari.inst_id] using extract base test d Term.var
    constructor
    · intro t u v p q
      exact joins (toStrong (.trans (.rev (.many p)) (.many q)))
    · intro u v
      exact ⟨toStrong, fun h => meet_eq (joins h)⟩
  · rintro ⟨cr, eq⟩
    exact all_to_one (test_of_same cr eq)

theorem criterion (base : Basis R)
    (sound : ∀ {u v}, R u v → Converts Step u v) :
    FreshTest R ↔ (Confluent R ∧ ∀ {u v}, Converts R u v ↔ Converts Step u v) := by
  constructor
  · exact fun test => (one_criterion base sound).mp (all_to_one test)
  · exact fun h => test_of_same h.1 h.2

/-- In particular, when the equations are fixed, this characterizes confluence alone. -/
theorem same_theory (base : Basis R)
    (same : ∀ {u v}, Converts R u v ↔ Converts Step u v) :
    Confluent R ↔ FreshTest R := by
  have e := criterion base (fun r => same.mp (.step r))
  exact ⟨fun cr => e.mpr ⟨cr, same⟩, fun h => (e.mp h).1⟩

end
end Strong.JoinCriterion
