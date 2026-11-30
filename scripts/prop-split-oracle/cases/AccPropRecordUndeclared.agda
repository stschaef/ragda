-- A Prop record declared neither inductive nor coinductive may be matched
-- into any target (checkPropSplit's recordInduction = Nothing arm).
{-# OPTIONS --prop #-}
module AccPropRecordUndeclared where

data Nat : Set where
  zero : Nat

data P : Prop where
  a : P

record R : Prop where
  constructor mk
  field
    x : P

f : R → Nat
f (mk y) = zero
