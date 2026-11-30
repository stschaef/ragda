module AccRecGenParam where

open import Agda.Primitive
open import Agda.Builtin.Equality

private
  variable
    ℓ ℓ' : Level
    A : Set ℓ
    B : Set ℓ'

record R {C : Set ℓ} (f : C → C) : Set ℓ where
  field x : C

R' : {ℓ : Level} {C : Set ℓ} (f : C → C) → Set ℓ
R' = R

x' : {ℓ : Level} {C : Set ℓ} {f : C → C} → R f → C
x' = R.x
