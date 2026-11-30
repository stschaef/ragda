{-# OPTIONS --cubical #-}
module RejTranspSigmaEtaSwap where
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
t : (p : Σ A (λ _ → A)) →
    transp (λ i → Σ A (λ _ → A)) i0 p ≡ (transp (λ _ → A) i0 (snd p) , transp (λ _ → A) i0 (fst p))
t p = refl
