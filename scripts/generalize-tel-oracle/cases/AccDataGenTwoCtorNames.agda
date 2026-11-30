module AccDataGenTwoCtorNames where

open import Agda.Primitive
open import Agda.Builtin.Equality

private
  variable
    ℓ ℓ' : Level
    A : Set ℓ
    B : Set ℓ'

-- ℓ is a dependency of A, generalised afresh in the constructor.
data P (f : A → B) : Set where
  p : ℓ ≡ ℓ → P f

p' : {ℓ : Level} {A : Set ℓ} {ℓ' : Level} {B : Set ℓ'} {f : A → B} → ℓ ≡ ℓ → P f
p' = p
