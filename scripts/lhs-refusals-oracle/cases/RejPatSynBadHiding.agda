module RejPatSynBadHiding where

open import Agda.Builtin.Nat

pattern ss n = suc (suc n)

f : Nat → Nat
f (ss {n}) = n
f _        = 0
