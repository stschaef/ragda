{-# OPTIONS --cubical #-}
module RejHCompHIT where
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
data S¹ : Set where
  base : S¹
  loop : base ≡ base
t : (φ : I) → hcomp {φ = φ} (λ _ _ → base) base ≡ base
t φ = refl
