module AccDataGenParamSplit where

open import Agda.Primitive
open import Agda.Builtin.Equality

private
  variable
    ℓ ℓ' : Level
    A : Set ℓ
    B : Set ℓ'

data D {C : Set ℓ} (f : C → C) : Set ℓ
data D f where
  c : D f

D' : {ℓ : Level} {C : Set ℓ} (f : C → C) → Set ℓ
D' = D
