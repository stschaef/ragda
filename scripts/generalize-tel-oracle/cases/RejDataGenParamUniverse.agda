module RejDataGenParamUniverse where

open import Agda.Primitive
open import Agda.Builtin.Equality

private
  variable
    ℓ ℓ' : Level
    A : Set ℓ
    B : Set ℓ'

data Bad {C : Set ℓ} (a : C) : Set ℓ where
  b : (P : Set ℓ) → Bad a
