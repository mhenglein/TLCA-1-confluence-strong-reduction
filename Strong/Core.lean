namespace Strong

inductive Term where
  | var (x : Nat)
  | I | K | S
  | app (f a : Term)
  deriving Repr, DecidableEq

open Term
infixl:70 " ◇ " => Strong.Term.app

def occ (x : Nat) : Term → Bool
  | var y => x == y
  | I | K | S => false
  | app a b => occ x a || occ x b

def bound : Term → Nat
  | var y => y + 1
  | I | K | S => 0
  | app a b => max (bound a) (bound b)

def subst (x : Nat) (u : Term) : Term → Term
  | var y => if x = y then u else var y
  | I => I
  | K => K
  | S => S
  | app a b => subst x u a ◇ subst x u b

def br (x : Nat) : Term → Term
  | var y => if x = y then I else K ◇ var y
  | I => K ◇ I
  | K => K ◇ K
  | S => K ◇ S
  | app a b =>
    if occ x a = false ∧ occ x b = false then K ◇ (a ◇ b)
    else if occ x a = false ∧ b = var x then a
    else S ◇ br x a ◇ br x b

inductive Step : Term → Term → Prop where
  | i {a} : Step (I ◇ a) a
  | k {a b} : Step (K ◇ a ◇ b) a
  | s {a b c} : Step (S ◇ a ◇ b ◇ c) (a ◇ c ◇ (b ◇ c))
  | left {a a' b} : Step a a' → Step (a ◇ b) (a' ◇ b)
  | right {a b b'} : Step b b' → Step (a ◇ b) (a ◇ b')
  | abs (x : Nat) {a b} : Step a b → Step (br x a) (br x b)

inductive Star {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl {a} : Star R a a
  | cons {a b c} : R a b → Star R b c → Star R a c

abbrev Red := Star Step

def Confluent {α : Type} (R : α → α → Prop) : Prop :=
  ∀ {a b c}, Star R a b → Star R a c → ∃ d, Star R b d ∧ Star R c d

end Strong
