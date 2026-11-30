{-# OPTIONS --cubical #-}
module IwcMain2 where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primIMax to _∨_)
open import Agda.Builtin.Cubical.Path
open import IwcDef2 using (F)

refl : ∀ {a} {A : Set a} {x : A} → x ≡ x
refl {x = x} = λ _ → x

module _ {ℓ : I → Level} (A : (i : I) → Set (ℓ i)) (φ : I) where
  _ : F (A φ) (A (φ ∨ i1)) ≡ F (A φ) (A i1)
  _ = refl
