module RejAbsurdLamHiddenInsert where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data ⊥ : Set where

f : {_ : ⊥} → Nat
f = λ ()
