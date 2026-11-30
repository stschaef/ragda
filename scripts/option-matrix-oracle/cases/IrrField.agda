module IrrField where

data T : Set where
  tt : T

record R : Set where
  field
    x   : T
    .p  : T

f : .T → T
f _ = tt
