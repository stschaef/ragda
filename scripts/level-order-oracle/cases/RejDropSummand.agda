{-# OPTIONS --cubical #-}
-- Two different atoms `ℓ φ` and `ℓ i1` must never be merged: no cumulativity,
-- so `Set (ℓ φ ⊔ ℓ i1)` is not `Set (ℓ φ)`.
module RejDropSummand where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primIMax to _∨_)

module _ {ℓ : I → Level} (φ : I) where
  t : Set (ℓ φ ⊔ ℓ (φ ∨ i1)) → Set (ℓ φ)
  t X = X
