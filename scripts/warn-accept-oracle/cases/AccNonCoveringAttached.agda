module AccNonCoveringAttached where

data Bool : Set where
  true false : Bool

data Unit : Set where
  tt : Unit

-- The pragma is attached: the coverage check of `f` reports nothing.
{-# NON_COVERING #-}
f : Bool → Unit
f true = tt
