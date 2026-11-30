module RejAbsurdLamWrongHiding where

open import Agda.Builtin.Nat

data ⊥ : Set where

-- [WrongHidingInLambda]
f : ⊥ → Nat
f = λ {}
