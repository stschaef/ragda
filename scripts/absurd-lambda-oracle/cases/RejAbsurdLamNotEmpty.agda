module RejAbsurdLamNotEmpty where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data ⊥ : Set where

f : Nat → Nat
f = λ ()
