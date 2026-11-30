{-# OPTIONS --cubical #-}
module AccHCompNatSuc where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to transp; primHComp to hcomp; primComp to comp; primIMax to _∨_; primIMin to _∧_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.List
open import Agda.Builtin.Nat
postulate
  A : Set
refl : ∀ {ℓ} {X : Set ℓ} {x : X} → x ≡ x
refl {x = x} = λ _ → x
-- hcomp at a constructor base is the constructor of the field-wise composition (defineCompData)
t : (φ : I) (n : Nat) → hcomp {φ = φ} (λ _ _ → suc n) (suc n) ≡ suc (hcomp {φ = φ} (λ _ _ → n) n)
t φ n = refl
