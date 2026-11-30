{-# OPTIONS --cubical #-}
module RejTranspFunNoDomain where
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
t : (f : A → B i0) (x : A) →
    transp (λ i → A → B i) i0 f x ≡ transp (λ i → B i) i0 (f x)
t f x = refl
