import Strong.David.Substitution

/-!
Tests of the literal statements of Lemmas 24 and 38 in arXiv:0905.2545v1.
The two flags of S represent the high bit (introduced by abstraction)
and the low bit (contractible). Subterm includes the root.
-/
namespace Strong.David.Labels

inductive L where
  | var (n : Nat)
  | I (mark : Bool)
  | K (mark : Bool)
  | S (high mark : Bool)
  | app (a b : L)
open L
local infixl:70 " •ₗ " => L.app

def erase : L → Term
  | var n => .var n
  | I _ => .I
  | K _ => .K
  | S _ _ => .S
  | app a b => erase a ◇ erase b

inductive Sub (t : L) : L → Prop where
  | here : Sub t t
  | left {a b} : Sub t a → Sub t (a •ₗ b)
  | right {a b} : Sub t b → Sub t (a •ₗ b)

/-- Definition 15. The S choice is available even on a constant application. -/
inductive Bracket (i : Bool) (x : Nat) : L → L → Prop where
  | hit : Bracket i x (var x) (I i)
  | const {a} : occ x (erase a) = false → Bracket i x a (K i •ₗ a)
  | split {a b u v} : Bracket i x a u → Bracket i x b v →
      Bracket i x (a •ₗ b) (S true i •ₗ u •ₗ v)

/-- Definition 16, including both contextual closures. -/
inductive MarkStep : L → L → Prop where
  | i {a} : MarkStep (I true •ₗ a) a
  | k {a b} : MarkStep (K true •ₗ a •ₗ b) a
  | s {h a b c} : MarkStep (S h true •ₗ a •ₗ b •ₗ c) (a •ₗ c •ₗ (b •ₗ c))
  | merge {i a b} : MarkStep (S true i •ₗ (K i •ₗ a) •ₗ (K i •ₗ b)) (K i •ₗ (a •ₗ b))
  | abs {i x a b u v} : MarkStep a b → Bracket i x a u → Bracket i x b v → MarkStep u v
  | left {a a' b} : MarkStep a a' → MarkStep (a •ₗ b) (a' •ₗ b)
  | right {a b b'} : MarkStep b b' → MarkStep (a •ₗ b) (a •ₗ b')

def Lemma24 : Prop :=
  ∀ {i j x y u u' t t'}, Bracket i y u t → Bracket j x u' t' → Sub t t' →
    Sub t u' ∨ (i = j ∧ x = y ∧ Sub u u')

theorem not_lemma24 : ¬ Lemma24 := by
  intro h
  have p : Bracket false 0 (K false) (K false •ₗ K false) := .const rfl
  have q : Bracket false 1 (var 0 •ₗ K false)
      (S true false •ₗ (K false •ₗ var 0) •ₗ (K false •ₗ K false)) :=
    .split (.const rfl) (.const rfl)
  rcases h p q (.right .here) with m | ⟨_, e, _⟩
  · cases m with
    | left t => cases t
    | right t => cases t
  · cases e

/-- Every labelled term is a labelling of its erasure. -/
def Lemma38 : Prop := ∀ {a b}, MarkStep a b → Beta (erase a) (erase b)

theorem beta_fresh {a b x} (d : Beta a b) (f : occ x a = false) : occ x b = false := by
  induction d with
  | i => exact f
  | k => simp [occ] at f; exact f.1
  | s => simp [occ] at f; simp [occ, f]
  | merge => simpa [occ] using f
  | shrink e => cases e
  | left _ ih => simp [occ] at f; simp [occ, ih f.1, f.2]
  | right _ ih => simp [occ] at f; simp [occ, f.1, ih f.2]
  | abs y _ ih =>
    rw [occ_block] at f ⊢
    cases e : x == y
    · simp [e] at f; simp [ih f]
    · simp

theorem beta_K {t u} (d : Beta (Term.K ◇ t) u) : ∃ v, u = Term.K ◇ v := by
  generalize e : Term.K ◇ t = w at d
  cases d <;> try cases e
  · next g =>
      generalize k : Term.K = a at g
      cases g <;> try cases k
      next x a _ _ =>
        have s : Shape Term.K := k.symm ▸ block_shape x a
        cases s
  · exact ⟨_, rfl⟩
  · next x a b g =>
      have h := congrArg (run (Term.var x)) e
      rw [run_block, subst_same] at h
      have f : occ x t = false := by
        have m : occ x (Term.K ◇ t) = false := by rw [e, occ_block]; simp
        exact m
      have fa : occ x a = false := by rw [← h]; exact f
      exact ⟨_, block_fresh (beta_fresh g fa)⟩

theorem keeps_K {t u} (h : Star Beta (Term.K ◇ t) u) : ∃ v, u = Term.K ◇ v := by
  generalize e : Term.K ◇ t = a at h
  induction h generalizing t with
  | refl => exact ⟨_, e.symm⟩
  | cons g _ ih =>
    rw [← e] at g
    obtain ⟨_, eq⟩ := beta_K g
    exact ih eq.symm

def before := K false •ₗ (I true •ₗ var 0 •ₗ var 1)
def after := S true false •ₗ (K false •ₗ var 0) •ₗ (K false •ₗ var 1)

theorem marked : MarkStep before after :=
  .abs (x := 2) (i := false) (.left .i) (.const rfl) (.split (.const rfl) (.const rfl))

theorem no_erased_path : ¬ Star Beta (erase before) (erase after) := by
  intro d
  obtain ⟨_, e⟩ := keeps_K (t := Term.I ◇ Term.var 0 ◇ Term.var 1) d
  cases e

theorem not_lemma38 : ¬ Lemma38 := fun h => no_erased_path (.single (h marked))

end Strong.David.Labels
