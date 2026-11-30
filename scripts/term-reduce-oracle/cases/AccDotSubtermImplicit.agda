-- Succeed/SubTermination's `hidden` shape: the implicit argument of the
-- recursive call is inferred (a solved meta, `g x`), the implicit pattern is
-- the dot `.(suc (g x))`, and the decrease is visible only once the meta is
-- read through before the syntactic comparison -- as upstream's clauses are
-- `instantiateFull`ed before termination checking.
module AccDotSubtermImplicit where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

postulate
  g : Nat → Nat

data D : Nat → Set where
  c : (x : Nat) → D (suc (g x))

postulate
  e : (x : Nat) → D (g x)

f : {n : Nat} → D n → Nat
f (c x) = f (e x)
