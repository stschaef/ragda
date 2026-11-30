{-# OPTIONS --cubical #-}
-- `ℓ (φ ∨ i1)` reduces to `ℓ i1` with a system-made i1; the other side's i1
-- is the user's.  The two must be one summand (Ord Term ignores ConInfo).
module AccSysUserI1 where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primIMax to _∨_)

module _ {ℓ : I → Level} (φ : I) where
  t1 : Set (ℓ φ ⊔ ℓ i1) → Set (ℓ (φ ∨ i1) ⊔ ℓ φ)
  t1 X = X

  t2 : Set (ℓ (φ ∨ i1) ⊔ ℓ φ) → Set (ℓ i1 ⊔ ℓ φ)
  t2 X = X

  t3 : Set (ℓ i1 ⊔ ℓ (φ ∨ i1)) → Set (ℓ i1)
  t3 X = X

  t4 : Set (ℓ (φ ∨ i1)) → Set (ℓ i1 ⊔ ℓ (φ ∨ i1) ⊔ ℓ (i1 ∨ φ))
  t4 X = X
