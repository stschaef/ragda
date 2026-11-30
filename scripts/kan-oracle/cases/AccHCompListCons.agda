{-# OPTIONS --cubical #-}
module AccHCompListCons where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to transp; primHComp to hcomp; primComp to comp; primIMax to _∨_; primIMin to _∧_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.List
open import Agda.Builtin.Nat
postulate
  A : Set
refl : ∀ {ℓ} {X : Set ℓ} {x : X} → x ≡ x
refl {x = x} = λ _ → x
t : (φ : I) (x : A) (xs : List A) →
    hcomp {φ = φ} (λ _ _ → x ∷ xs) (x ∷ xs)
      ≡ (comp (λ _ → A) {φ} (λ _ _ → x) x ∷ comp (λ _ → List A) {φ} (λ _ _ → xs) xs)
t φ x xs = refl
