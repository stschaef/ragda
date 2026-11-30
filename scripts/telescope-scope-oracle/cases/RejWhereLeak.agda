module RejWhereLeak where

open import Agda.Builtin.Nat

module Star where
  S : Set₁
  S = Set

f : Nat
f = x
  where
    open Star
    x : Nat
    x = 0

-- Neither the where-bound x nor the where-opened S survives f.
g : S
g = Nat
