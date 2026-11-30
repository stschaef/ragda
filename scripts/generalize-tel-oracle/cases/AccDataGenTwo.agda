module AccDataGenTwo where

open import Agda.Primitive
open import Agda.Builtin.Equality

private
  variable
    ℓ ℓ' : Level
    A : Set ℓ
    B : Set ℓ'

data P (f : A → B) : Set where
  p : P f

P' : {ℓ : Level} {A : Set ℓ} {ℓ' : Level} {B : Set ℓ'} → (A → B) → Set
P' = P
