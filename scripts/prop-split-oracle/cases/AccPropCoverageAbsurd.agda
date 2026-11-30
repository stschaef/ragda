-- No clause matches on `Even`, so only the coverage checker can split it:
-- for the missing `g (suc n) e` it finds `Even (suc n)` empty.  split'
-- returns that absurd clause before checkSortOfSplitVar, so the Set target
-- is never sort-checked.
{-# OPTIONS --prop #-}
module AccPropCoverageAbsurd where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Even : Nat → Prop where
  ez : Even zero

g : (n : Nat) → Even n → Nat
g zero e = zero
