module RejLetLiteral where

open import Agda.Builtin.Nat

f : Nat → Nat
f n = let 0 = n in 1
