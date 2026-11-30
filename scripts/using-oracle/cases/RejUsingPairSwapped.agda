module RejUsingPairSwapped where

open import UsingBase

-- The variables bound the wrong way round would make `swap` the identity.
swap : {A : Set} → A × A → A × A
swap p using a , b ← p = b , a

bad : swap (true , false) ≡ (true , false)
bad = refl
