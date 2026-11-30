{-# OPTIONS --cubical #-}
module AccHCompFun where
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
t : (φ : I) (f : I → A → C) (x : A) →
    hcomp {φ = φ} (λ i _ → f i) (f i0) x ≡ hcomp {φ = φ} (λ i _ → f i x) (f i0 x)
t φ f x = refl
