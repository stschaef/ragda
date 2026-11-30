module AccDataGenTwoCtorDependencyFresh where

open import Agda.Primitive
open import Agda.Builtin.Equality

private
  variable
    ℓ ℓ' : Level
    A : Set ℓ
    B : Set ℓ'

-- ℓ and ℓ' are only *dependencies* of the collected A and B, so the scope
-- checker binds no local for them and the constructor generalises ℓ afresh.
data P (f : A → B) : Set where
  p : ℓ ≡ ℓ → P f

p' : {ℓ : Level} {A : Set ℓ} {ℓ' : Level} {B : Set ℓ'} {f : A → B} → ℓ' ≡ ℓ' → P f
p' = p
