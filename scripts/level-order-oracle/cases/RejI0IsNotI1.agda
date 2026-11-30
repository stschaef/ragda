{-# OPTIONS --cubical #-}
-- `φ ∨ i0` is `φ`, so the right side is `Set (ℓ φ)` and misses `ℓ i1`.
module RejI0IsNotI1 where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primIMax to _∨_)

module _ {ℓ : I → Level} (φ : I) where
  t : Set (ℓ i1 ⊔ ℓ φ) → Set (ℓ (φ ∨ i0) ⊔ ℓ φ)
  t X = X
