module RejTermMutual where

open import Agda.Builtin.Nat

f : Nat → Nat
g : Nat → Nat

f zero    = zero
f (suc n) = g (suc n)

g zero    = zero
g (suc n) = f (suc (suc n))
