{-# OPTIONS --cubical #-}
module RejTranspSigmaFstBase where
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
t : (p : Σ (B i0) (λ _ → A)) → fst (transp (λ i → Σ (B i) (λ _ → A)) i0 p) ≡ transp (λ i → B i0) i0 (fst p)
t p = refl
