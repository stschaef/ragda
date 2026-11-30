{-# OPTIONS --cubical #-}
module RejSystemFallThroughWrong where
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
postulate b : A
f : (k i : I) → Partial (k ∨ ~ i) A
f k i (k = i1) = a
f k i (i = i0) = a
t : (k : I) → f k i0 itIsOne ≡ b
t k = refl
