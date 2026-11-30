{-# OPTIONS --cubical #-}
module AccTranspString where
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
open import Agda.Builtin.String
open import Agda.Builtin.Char
t : (φ : I) (s : String) → transp (λ _ → String) φ s ≡ s
t φ s = refl
u : (φ : I) (c : Char) → transp (λ _ → Char) φ c ≡ c
u φ c = refl
