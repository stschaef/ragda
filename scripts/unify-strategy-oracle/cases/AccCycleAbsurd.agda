-- The relevant sibling of RejCycleUnderProp / RejCycleUnderIrrelevant:
-- with `t` taking a relevant argument of a type in Set, `x =?= t x` IS a
-- Cycle and the absurd clause is fine.
module AccCycleAbsurd where

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

data Empty : Set where

data T : Set where
  w : T
  t : T -> T

f : (x : T) -> x == t x -> Empty
f x ()
