module Instance where

data T : Set where
  tt : T

record C (A : Set) : Set where
  field c : A
open C {{...}}

instance
  iT : C T
  iT = record { c = tt }

x : T
x = c
