{-# OPTIONS --cubical #-}
module AccTranspSigmaSnd where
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
postulate
  D : I → A → Set
t : (φ : I) (p : Σ A (D i0)) →
    snd (transp (λ i → Σ A (D i)) i0 p) ≡ transp (λ i → D i (transp (λ k → A) (~ i) (fst p))) i0 (snd p)
t φ p = refl
