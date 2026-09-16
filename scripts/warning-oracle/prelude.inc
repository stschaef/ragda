-- Shared by every body in this suite.  Nothing here raises a warning; the
-- one declaration that differs between a row and its twin is in the body.
data Empty : Set where

data Unit : Set where
  unit : Unit

data Bool : Set where
  true false : Bool

-- The `T true = Unit; T false = Empty` discriminator.  A row that has to show
-- *which* value was chosen -- and not merely that some value type-checked --
-- goes through this, because a plain type error would not say which.
T : Bool -> Set
T true  = Unit
T false = Empty
