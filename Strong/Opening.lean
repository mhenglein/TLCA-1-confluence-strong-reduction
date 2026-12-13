import Strong.Expansion

/-!
An expansion of S also suffices without any plain variable names.
It is enough that every plain bracket can reach its chosen output.
-/
namespace Strong.JoinCriterion
open Term David

/-- A policy can always be reached from the plain output on the same input. -/
def FromPlain (A : Nat → Term → Term) : Prop :=
  ∀ x t, Star (WithBracket A) (block x t) (A x t)

namespace FromPlain
variable {A : Nat → Term → Term}

private theorem applyBlock (x : Nat) (t u : Term) :
    Star (WithBracket A) (block x t ◇ u) (subst x u t) := by
  induction t with
  | var y =>
    by_cases h : x = y
    · simp [block, subst, h]; exact .single .i
    · simp [block, subst, h]; exact .single .k
  | app a b ia ib =>
    rw [block, subst]
    split
    · next h =>
        rw [subst_fresh h.1, subst_fresh h.2]
        exact .single .k
    · exact .cons .s ((basis A).app ia ib)
  | _ => exact .single .k

private theorem under (prep : FromPlain A) (x : Nat) {a b}
    (h : Star (WithBracket A) a b) : Star (WithBracket A) (block x a) (A x b) :=
  (prep x a).trans (Star.lift (A x) (WithBracket.abs x) h)

private theorem lastHole {x a b} (ax : occ x a = false) (bx : occ x b = false) :
    Star (WithBracket A) (block x (sBody a b x)) (S ◇ a ◇ b) := by
  rw [← Reach.close_S x ax bx]
  exact optimize (Choice.plain _ _)

private theorem first (grow : Star (WithBracket A) S sMark) {p x z}
    (px : occ x p = false) (pz : occ z p = false) (xz : x ≠ z) :
    Star (WithBracket A) (S ◇ p) (block x (block z (sBody p (var x) z))) := by
  refine ((basis A).app grow .refl).trans ?_
  rw [← s_first px pz xz]
  exact applyBlock 0 _ p

theorem partialS (prep : FromPlain A) (grow : Star (WithBracket A) S sMark)
    {p x} (px : occ x p = false) :
    Star (WithBracket A) (S ◇ p) (A x (S ◇ p ◇ var x)) := by
  let z := max (bound p) x + 1
  have pz : occ z p = false := occ_bound (by unfold z; omega)
  have xz : x ≠ z := by unfold z; omega
  exact (first grow px pz xz).trans (under prep x (lastHole pz (distinctAtoms xz.symm)))

theorem split (prep : FromPlain A) (grow : Star (WithBracket A) S sMark)
    {p q x} (px : occ x p = false) (qx : occ x q = false) :
    Star (WithBracket A) (S ◇ p ◇ q) (A x (sBody p q x)) := by
  let y := max (bound p) x + 1
  have py : occ y p = false := occ_bound (by unfold y; omega)
  have yx : y ≠ x := by unfold y; omega
  refine ((basis A).app (first grow py px yx) .refl).trans (.trans ?_ (prep x _))
  rw [← s_second py px qx yx]
  exact applyBlock y _ q

theorem bare (ok : Allowed A) (prep : FromPlain A) (grow : Star (WithBracket A) S sMark)
    (x : Nat) : Star (WithBracket A) S (A x (S ◇ var x)) := by
  let y := x+1
  let z := x+2
  have xy : occ y (var x) = false := distinctAtoms (by unfold y; omega)
  have xz : occ z (var x) = false := distinctAtoms (by unfold z; omega)
  have yz : y ≠ z := by unfold y z; omega
  have fresh : occ x sMark = false := rfl
  have eq : block x (block y (block z (sBody (var x) (var y) z))) = sMark := by
    rw [← s_first xy xz yz]
    exact block_open (a := block 1 (block 2 (sBody (var 0) (var 1) 2))) (y := 0) fresh
  refine grow.trans ?_
  rw [← eq]
  apply under prep
  have h := (under prep y (lastHole (A := A) (b := var y) xz (distinctAtoms yz.symm))).trans
    (optimize (B := A) (ok y (S ◇ var x ◇ var y)))
  rw [br_eta (a := S ◇ var x) xy] at h
  exact h

private theorem finish (ok : Allowed A) {x t u v} (start : Star (WithBracket A) t (A x u))
    (p : Star (WithBracket A) u v) : Star (WithBracket A) t (br x v) :=
  start.trans ((Star.lift (A x) (WithBracket.abs x) p).trans (optimize (ok x v)))

theorem lifting (ok : Allowed A) (prep : FromPlain A) (grow : Star (WithBracket A) S sMark) :
    Lifting (Star (WithBracket A)) where
  refl := .refl
  i := .single .i
  k := .single .k
  s := .single .s
  app := (basis A).app
  bare := fun p => finish ok (bare ok prep grow _) p
  partialS := fun hx p => finish ok (partialS prep grow hx) p
  split := by
    intro x a b v p
    refine finish ok (split prep grow (Minari.occ_br x a) (Minari.occ_br x b)) ?_
    exact ((basis A).app (reapply (Choice.canonical x a)) (reapply (Choice.canonical x b))).trans p

theorem simulate (ok : Allowed A) (prep : FromPlain A) (grow : Star (WithBracket A) S sMark)
    {u v} (h : Step u v) : Star (WithBracket A) u v :=
  (lifting ok prep grow).simulate h

theorem confluence (ok : Allowed A) (prep : FromPlain A) (grow : Star (WithBracket A) S sMark) :
    Confluent (WithBracket A) := by
  intro t a b p q
  obtain ⟨_, r, s⟩ := common_reduct David.confluence (sound ok) (sound ok) p q
  exact ⟨_, Star.bind id (simulate ok prep grow) r, Star.bind id (simulate ok prep grow) s⟩

end FromPlain
end Strong.JoinCriterion
