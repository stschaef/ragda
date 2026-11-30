module RejDuplicateFieldFirstIllTyped where

data Bool : Set where
  true false : Bool

record D : Set where
  field x : Bool

-- The first assignment is checked.
d : D
d = record { x = D ; x = true }
