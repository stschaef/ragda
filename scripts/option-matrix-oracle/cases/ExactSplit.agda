module ExactSplit where

data B : Set where
  t f : B

g : B → B → B
g t t = t
g _ _ = f
