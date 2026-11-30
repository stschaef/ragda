-- ragda-error: SplitInProp
-- AccPropRecordUndeclared with the record declared inductive: the
-- recordInduction = Nothing exemption no longer applies.
{-# OPTIONS --prop #-}
module RejPropRecordInductive where

data Nat : Set where
  zero : Nat

data P : Prop where
  a : P

record R : Prop where
  inductive
  constructor mk
  field
    x : P

f : R → Nat
f (mk y) = zero
