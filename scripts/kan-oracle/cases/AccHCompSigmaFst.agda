{-# OPTIONS --cubical #-}
module AccHCompSigmaFst where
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
open import Agda.Builtin.Sigma
t : (φ : I) (f : I → Σ A (λ _ → C)) →
    fst (hcomp {φ = φ} (λ i _ → f i) (f i0)) ≡ comp (λ _ → A) {φ} (λ i _ → fst (f i)) (fst (f i0))
t φ f = refl
