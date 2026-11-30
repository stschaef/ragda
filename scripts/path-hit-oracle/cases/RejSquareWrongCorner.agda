{-# OPTIONS --cubical #-}
module RejSquareWrongCorner where
open import Agda.Primitive.Cubical renaming (primINeg to ~_; primIMin to _∧_; primIMax to _∨_)
open import Agda.Builtin.Cubical.Path

refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} = λ _ → x

sq : {A : Set} {x y : A} (p : x ≡ y) → PathP (λ i → p i ≡ y) p refl
sq p = λ i j → p (i ∧ j)
