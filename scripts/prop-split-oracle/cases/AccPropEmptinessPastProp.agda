-- The emptiness check for R's absurd pattern splits a non-empty
-- proposition first (field p): with splitLast's dummy Prop target that is
-- a plain "not empty" and the search moves on to the empty field e.
-- Without the target it is a SplitInProp error from inside isEmptyType.
{-# OPTIONS --prop #-}
module AccPropEmptinessPastProp where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data P : Prop where
  a b : P

data Even : Nat → Set where
  ez : Even zero

record R : Set where
  field
    p : P
    e : Even (suc zero)

g : R → Nat
g ()
