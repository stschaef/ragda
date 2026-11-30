{-# OPTIONS --cubical #-}
module RejHCompNatVar where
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
-- hcomp at Nat with a stuck base stays stuck.
t : (φ : I) (n : Nat) → hcomp {φ = φ} (λ _ _ → n) n ≡ n
t φ n = refl
