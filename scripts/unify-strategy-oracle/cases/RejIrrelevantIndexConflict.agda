-- An equation at an irrelevant index is skipped (SkipIrrelevantEquation),
-- never refuted: `c1` builds `D zero` as far as matching is concerned, and
-- its clause is missing.  A Conflict on `suc zero =?= zero` would drop it.
module RejIrrelevantIndexConflict where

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
