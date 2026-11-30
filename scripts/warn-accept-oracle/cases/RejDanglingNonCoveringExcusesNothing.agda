module RejDanglingNonCoveringExcusesNothing where

data Bool : Set where
  true false : Bool

data Unit : Set where
  tt : Unit

-- The pragma precedes a data type, not `f`: `f` is still coverage checked.
{-# NON_COVERING #-}
data D : Set where
  d : D

f : Bool → Unit
f true = tt
