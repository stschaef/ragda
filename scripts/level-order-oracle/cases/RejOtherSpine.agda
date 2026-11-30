{-# OPTIONS --cubical #-}
-- Same head variable, arguments swapped: `ℓ φ ψ` and `ℓ ψ φ` share all but
-- the spine and must stay two summands.
module RejOtherSpine where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primIMax to _∨_)

module _ {ℓ : I → I → Level} (φ ψ : I) where
  t : Set (ℓ φ ψ ⊔ ℓ ψ φ) → Set (ℓ ψ φ)
  t X = X
