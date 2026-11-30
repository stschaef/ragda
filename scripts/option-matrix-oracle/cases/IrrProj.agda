module IrrProj where

data T : Set where
  tt : T

record R : Set where
  field
    .p : T

g : R → T
g r = R.p r
