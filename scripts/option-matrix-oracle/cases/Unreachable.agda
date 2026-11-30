module Unreachable where

data B : Set where
  t f : B

g : B → B
g t = f
g f = t
g _ = t
