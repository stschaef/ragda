module RejWhereDefLeak where

open import Agda.Builtin.Nat

f : Nat
f = x
  where
    x : Nat
    x = 0

g : Nat
g = x
