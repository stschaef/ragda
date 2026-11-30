{-# OPTIONS --cubical #-}
module AccTranspFamPi where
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
-- A dependent codomain: the domain transport is substituted into it.
postulate
  D : I → A → Set
t : (g : (x : A) → D i0 x) (x : A) →
    transp (λ i → (y : A) → D i y) i0 g x
      ≡ transp (λ i → D i (transp (λ _ → A) i x)) i0 (g (transp (λ _ → A) i0 x))
t g x = refl
