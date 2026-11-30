{-# OPTIONS --cubical #-}
module IwcMain where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primIMax to _∨_; primIMin to _∧_; primINeg to ~_; primTransp to transp)
open import Agda.Builtin.Cubical.Path
open import IwcDef using (isEquiv)

refl : ∀ {a} {A : Set a} {x : A} → x ≡ x
refl {x = x} = λ _ → x

module _ {ℓ : I → Level} (A : (i : I) → Set (ℓ i)) (φ : I) where
  coei→1 : A φ → A i1
  coei→1 = transp (λ j → A (φ ∨ j)) φ

  γ : (k : I) → Set (ℓ φ ⊔ ℓ (φ ∨ k))
  γ k = isEquiv (transp (λ j → A (φ ∨ (j ∧ k))) (φ ∨ ~ k))

  _ : γ i1 ≡ isEquiv coei→1
  _ = refl
