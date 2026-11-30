-- Test/Fail/Issue8694: `t` takes its argument irrelevantly, so
-- `x =?= t x` is not a Cycle (`t w = t (t w)` definitionally).
--
-- A `Fail*` row: upstream fixed this after the installed agda 2.9.0 was
-- built (b8c4138351, #8702), so the reference binary still accepts it.
module FailCycleUnderIrrelevant where

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

data Empty : Set where

data T : Set where
  w : T
  t : .T -> T

f : (x : T) -> x == t x -> Empty
f x ()

boom : Empty
boom = f (t w) refl
