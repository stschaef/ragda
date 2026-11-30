{-# OPTIONS --prop #-}
-- Test/Fail/Issue8694-prop: `x =?= t (squash x)` is not a Cycle, because
-- the occurrence of `x` is inside an argument of Prop type, which is
-- irrelevant (`t (squash x) = t (squash w)` definitionally).  A Cycle here
-- makes the absurd clause of `f` a proof of Empty.
--
-- A `Fail*` row: upstream fixed this after the installed agda 2.9.0 was
-- built (b8c4138351, #8702), so the reference binary still accepts it.
module FailCycleUnderProp where

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

data Empty : Set where

data Squash (A : Set) : Prop where
  squash : A -> Squash A

data T : Set where
  w : T
  t : Squash T -> T

f : (x : T) -> x == t (squash x) -> Empty
f x ()

boom : Empty
boom = f (t (squash w)) refl
