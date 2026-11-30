module RejAlienFieldRealIllTyped where

data Bool : Set where
  true false : Bool

record D : Set where
  field x : Bool

-- The real field is still checked, in a record expression and in an update.
d : D
d = record { y = true ; x = D }
