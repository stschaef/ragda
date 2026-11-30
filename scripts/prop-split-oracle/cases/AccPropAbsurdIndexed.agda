-- An absurd pattern at an *indexed* proposition: isEmptyType has to split
-- `Even (suc zero)` to see that no constructor fits.  Upstream's splitLast
-- gives that split a dummy Prop target (Coverage.hs:1219), so
-- checkSortOfSplitVar's checkPropSplit passes.
{-# OPTIONS --prop #-}
module AccPropAbsurdIndexed where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Even : Nat → Prop where
  ez : Even zero

f : Even (suc zero) → Nat
f ()

record R : Set where
  field
    n : Nat
    e : Even (suc n)

g : R → Nat
g ()
