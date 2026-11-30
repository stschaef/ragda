module RejDataGenParamCtorLevel where

open import Agda.Primitive
open import Agda.Builtin.Equality

private
  variable
    ℓ ℓ' : Level
    A : Set ℓ
    B : Set ℓ'

data W {C : Set ℓ} (a : C) : Set (lsuc ℓ) where
  w : (P : Set ℓ) → W a

w' : {ℓ : Level} {C : Set ℓ} {a : C} → Set (lsuc ℓ) → W a
w' = w
