module RejPatSynTooFew where

open import Agda.Builtin.Nat

pattern ss n = suc (suc n)

f : Nat → Nat
f ss = 0
f _  = 1
