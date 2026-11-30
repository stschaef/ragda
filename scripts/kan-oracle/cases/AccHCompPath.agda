{-# OPTIONS --cubical #-}
module AccHCompPath where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to transp; primHComp to hcomp; primComp to comp; primIMax to _∨_; primIMin to _∧_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
postulate
  A : Set
  a : A
  B : I → Set
  C : Set
refl : ∀ {ℓ} {X : Set ℓ} {x : X} → x ≡ x
refl {x = x} = λ _ → x
t : (φ : I) (q : I → a ≡ a) (j : I) →
    hcomp {φ = φ} (λ i _ → q i) (q i0) j
      ≡ hcomp (λ i → primPOr φ (j ∨ (~ j)) (λ _ → q i j) (primPOr j (~ j) (λ _ → a) (λ _ → a))) (q i0 j)
t φ q j = refl
