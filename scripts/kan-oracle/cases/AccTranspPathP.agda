{-# OPTIONS --cubical #-}
module AccTranspPathP where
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
t : (φ : I) (p : a ≡ a) (j : I) →
    transp (λ i → a ≡ a) φ p j
      ≡ hcomp (λ i o → transp (λ _ → A) i (primPOr φ (j ∨ (~ j)) (λ _ → p j) (primPOr j (~ j) (λ _ → a) (λ _ → a)) o))
              (transp (λ _ → A) i0 (p j))
t φ p j = refl
