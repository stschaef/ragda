module RejLambdaPatternDataType where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

f : Nat → Nat
f = λ (suc n) → n
