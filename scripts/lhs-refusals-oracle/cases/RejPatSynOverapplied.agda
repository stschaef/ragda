module RejPatSynOverapplied where

open import Agda.Builtin.Nat

pattern two = suc (suc zero)

x : Nat
x = two 3
