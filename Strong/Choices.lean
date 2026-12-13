import Strong.David
import Strong.David.Peak

/-!
The two ends of a lifted reduction may use independently chosen bracket
algorithms. The admissible choices include both of David's unlabelled brackets
and the erasures of his set-valued brackets. All joins are constructed in
the original directed system.
-/

namespace Strong
open Term

/-- A choice can keep an S node even if an optimization is possible. -/
inductive Choice (x : Nat) : Term → Term → Prop where
  | i : Choice x (var x) I
  | k {a} : occ x a = false → Choice x a (K ◇ a)
  | eta {a} : occ x a = false → Choice x (a ◇ var x) a
  | pair {a b u v} : Choice x a u → Choice x b v → Choice x (a ◇ b) (S ◇ u ◇ v)

namespace Choice

theorem canonical (x : Nat) (a : Term) : Choice x a (br x a) := by
  induction a with
  | var y =>
    rw [br]; split
    · next e => subst y; exact .i
    · next e => exact .k (by simp [occ, e])
  | app a b ia ib =>
    rw [br]; split
    · next h => exact .k (by simp [occ, h])
    · split
      · next h => rw [h.2]; exact .eta h.1
      · exact .pair ia ib
  | _ => exact .k rfl

theorem plain (x : Nat) (a : Term) : Choice x a (David.block x a) := by
  induction a with
  | var y =>
    rw [David.block]; split
    · next e => subst y; exact .i
    · next e => exact .k (by simp [occ, e])
  | app a b ia ib =>
    rw [David.block]; split
    · next h => exact .k (by simp [occ, h])
    · exact .pair ia ib
  | _ => exact .k rfl

theorem fresh {x a u} (h : Choice x a u) : occ x u = false := by
  induction h with
  | i => rfl
  | k e => simp [occ, e]
  | eta e => exact e
  | pair _ _ ia ib => simp [occ, ia, ib]

theorem apply {x a u} (h : Choice x a u) : Red (u ◇ var x) a := by
  induction h with
  | i => exact .single .i
  | k => exact .single .k
  | eta => exact .refl
  | pair _ _ ia ib => exact .cons .s (Red.app ia ib)

theorem optimize {x a u} (h : Choice x a u) : Red u (br x a) := by
  simpa only [br_eta h.fresh] using Red.abs x h.apply

end Choice

/-- Free choice at each end and at every depth. -/
inductive Flexible : Term → Term → Prop where
  | i {a} : Flexible (I ◇ a) a
  | k {a b} : Flexible (K ◇ a ◇ b) a
  | s {a b c} : Flexible (S ◇ a ◇ b ◇ c) (a ◇ c ◇ (b ◇ c))
  | left {a b c} : Flexible a b → Flexible (a ◇ c) (b ◇ c)
  | right {a b c} : Flexible a b → Flexible (c ◇ a) (c ◇ b)
  | abs {x a b u v} : Choice x a u → Choice x b v → Flexible a b → Flexible u v

def Joinable (a b : Term) : Prop := ∃ d, Red a d ∧ Red b d

namespace Joinable

theorem ofRed {a b} (h : Red a b) : Joinable a b := ⟨_, h, .refl⟩

theorem flip {a b} (h : Joinable a b) : Joinable b a := by
  obtain ⟨_, p, q⟩ := h
  exact ⟨_, q, p⟩

theorem trans (cr : Confluent Step) {a b c} (h : Joinable a b) (g : Joinable b c) :
    Joinable a c := by
  obtain ⟨_, p, q⟩ := h
  obtain ⟨_, r, s⟩ := g
  obtain ⟨_, u, v⟩ := cr q r
  exact ⟨_, p.trans u, s.trans v⟩

theorem app {a b c d} (h : Joinable a b) (g : Joinable c d) : Joinable (a ◇ c) (b ◇ d) := by
  obtain ⟨_, p, q⟩ := h
  obtain ⟨_, r, s⟩ := g
  exact ⟨_, Red.app p r, Red.app q s⟩

theorem lift {x a b u v} (ha : Choice x a u) (hb : Choice x b v) (h : Joinable a b) :
    Joinable u v := by
  obtain ⟨w, p, q⟩ := h
  exact ⟨br x w, ha.optimize.trans (Red.abs x p), hb.optimize.trans (Red.abs x q)⟩

theorem chain {R : Term → Term → Prop} (cr : Confluent Step)
    (sim : ∀ {a b}, R a b → Joinable a b) {u v} (d : Star R u v) : Joinable u v := by
  induction d with
  | refl => exact .ofRed .refl
  | cons h _ ih => exact trans cr (sim h) ih

end Joinable

theorem Flexible.includes {a b} (d : Step a b) : Flexible a b := by
  induction d with
  | i => exact .i
  | k => exact .k
  | s => exact .s
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | abs x _ ih => exact .abs (.canonical x _) (.canonical x _) ih

theorem Flexible.sound {a b} (d : Flexible a b) : Joinable a b := by
  induction d with
  | i => exact .ofRed (.single .i)
  | k => exact .ofRed (.single .k)
  | s => exact .ofRed (.single .s)
  | left _ ih => exact ih.app (.ofRed .refl)
  | right _ ih => exact Joinable.app (.ofRed .refl) ih
  | abs p q _ ih => exact .lift p q ih

/-- No confluence premise is required for a single auxiliary step. -/
theorem David.Aux.sound {eta a b} (d : David.Aux eta a b) : Joinable a b := by
  induction d with
  | i => exact .ofRed (.single .i)
  | k => exact .ofRed (.single .k)
  | s => exact .ofRed (.single .s)
  | merge => exact .ofRed (Red.merge ..)
  | shrink => exact .ofRed (Red.eta _)
  | left _ ih => exact ih.app (.ofRed .refl)
  | right _ ih => exact Joinable.app (.ofRed .refl) ih
  | abs x _ ih => exact .lift (.plain x _) (.plain x _) ih

/-- A path may alternate the flexible algorithm and the unrestricted auxiliary rules. -/
def Mixed (a b : Term) := Flexible a b ∨ David.Aux true a b

theorem Mixed.sound {a b} (d : Mixed a b) : Joinable a b := d.elim Flexible.sound David.Aux.sound

/-- The two paths can even use different relations. The join uses only Step. -/
theorem common_reduct (cr : Confluent Step) {R T : Term → Term → Prop}
    (r : ∀ {a b}, R a b → Joinable a b) (t : ∀ {a b}, T a b → Joinable a b)
    {a b c} (p : Star R a b) (q : Star T a c) : Joinable b c :=
  Joinable.trans cr (Joinable.chain cr r p).flip (Joinable.chain cr t q)

theorem mixed_join {a b c} (p : Star Mixed a b) (q : Star Mixed a c) : Joinable b c :=
  common_reduct David.confluence Mixed.sound Mixed.sound p q

/-- Every system between the original and mixed closures is confluent. -/
theorem sandwich {R : Term → Term → Prop}
    (lo : ∀ {u v}, Step u v → Star R u v)
    (hi : ∀ {u v}, R u v → Star Mixed u v) : Confluent R := by
  intro a b c p q
  obtain ⟨d, f, g⟩ := mixed_join (Star.bind id hi p) (Star.bind id hi q)
  exact ⟨d, Star.bind id lo f, Star.bind id lo g⟩

theorem flexible_confluence : Confluent Flexible :=
  sandwich (fun h => .single (.includes h)) (fun h => .single (.inl h))

theorem mixed_confluence : Confluent Mixed :=
  sandwich (fun h => .single (.inl (.includes h))) (fun h => .single h)

end Strong
