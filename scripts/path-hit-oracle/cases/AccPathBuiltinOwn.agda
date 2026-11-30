{-# OPTIONS --cubical #-}
module AccPathBuiltinOwn where
open import Agda.Primitive.Cubical

-- The PATH builtin bound to a local copy of the real definition.
_≡_ : ∀ {ℓ} {A : Set ℓ} → A → A → Set ℓ
_≡_ {A = A} = PathP (λ i → A)

{-# BUILTIN PATH _≡_ #-}

postulate X : Set
postulate x : X

refl : x ≡ x
refl i = x
