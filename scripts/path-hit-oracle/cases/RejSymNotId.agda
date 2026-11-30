{-# OPTIONS --cubical #-}
module RejSymNotId where
open import Agda.Primitive.Cubical renaming (primINeg to ~_; primIMin to _∧_; primIMax to _∨_)
open import Agda.Builtin.Cubical.Path

refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} = λ _ → x

sym : ∀ {ℓ} {A : Set ℓ} {x y : A} → x ≡ y → y ≡ x
sym p = λ i → p (~ i)

symbad : {A : Set} {x : A} (p : x ≡ x) → sym p ≡ p
symbad p = refl
