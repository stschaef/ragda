{-# OPTIONS --without-K #-}
-- AccHduWithoutK's must-fail twin: after decomposing `x :: xs == y :: ys`
-- the heads are equal, not the head and its successor.  A decomposition that
-- read the new equations off the wrong sides (or dropped one) would accept.
module RejHduWrongSide where

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

data Vec (A : Set) : Nat -> Set where
  []   : Vec A zero
  _::_ : {n : Nat} -> A -> Vec A n -> Vec A (suc n)

f : {n : Nat} (x y : Nat) (xs ys : Vec Nat n) -> (x :: xs) == (y :: ys) -> x == suc y
f x .x xs .xs refl = refl
