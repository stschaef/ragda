-- AccEtaVarLambda's must-fail twin: `\ x y -> h y x` is NOT the variable `h`
-- (the arguments are swapped), so `\ x y -> h y x =?= q` has no Solution and
-- upstream is stuck.  Reading it as `h := q` would accept.
module RejEtaVarFlipped where

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

postulate q : Nat -> Nat -> Nat

data D : (Nat -> Nat -> Nat) -> Set where
  c : (h : Nat -> Nat -> Nat) -> D (\ x y -> h y x)

f : D q -> Nat
f (c h) = h zero zero
