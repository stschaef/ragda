module RejAlienFieldMissingReal where

data Bool : Set where
  true false : Bool

record D : Set where
  field x : Bool

-- The alien field does not stand in for the missing one: `x` is unsolved.
d : D
d = record { y = true }
