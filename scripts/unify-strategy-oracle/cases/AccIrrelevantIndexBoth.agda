-- RejIrrelevantIndexConflict's sibling: both clauses, accepted.
module AccIrrelevantIndexBoth where

data Bool : Set where
  true false : Bool

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

data D : .Nat -> Set where
  c0 : D zero
  c1 : D (suc zero)

f : D zero -> Bool
f c0 = true
f c1 = false
