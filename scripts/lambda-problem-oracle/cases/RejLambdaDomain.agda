module RejLambdaDomain where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

f : Nat → Nat
f = λ (x : Bool) → zero
