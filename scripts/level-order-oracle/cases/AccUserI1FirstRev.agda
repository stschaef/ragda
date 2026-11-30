{-# OPTIONS --cubical #-}
-- The user's `ℓ i1` is interned before `ℓ φ` and the reduced one after, so
-- by TermId they sorted on opposite sides of `ℓ φ`: rejected cold before the
-- fix, no interface involved.
module AccUserI1FirstRev where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primIMax to _∨_)

module _ {ℓ : I → Level} (φ : I) where
  u : Set (ℓ i1) → Set (ℓ i1)
  u X = X
  v : Set (ℓ φ) → Set (ℓ φ)
  v X = X
  t : Set (ℓ (φ ∨ i1) ⊔ ℓ φ) → Set (ℓ i1 ⊔ ℓ φ)
  t X = X
