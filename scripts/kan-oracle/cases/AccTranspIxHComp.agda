{-# OPTIONS --cubical #-}
module AccTranspIxHComp where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to transp; primHComp to hcomp; primComp to comp; primIMax to _∨_; primIMin to _∧_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
data Vec (X : Set) : Nat → Set where
  [] : Vec X zero
  _∷_ : ∀ {n} → X → Vec X n → Vec X (suc n)
postulate
  A B : Set
  p : A ≡ B
  q : A ≡ A
  a : A
  m : Nat
  r : zero ≡ m
-- trD's hcomp clause for an indexed type
t : (ψ : I) (x : Vec A m) →
    transp (λ i → Vec (p i) m) i0 (hcomp {φ = ψ} (λ _ _ → x) x)
      ≡ hcomp {φ = ψ} (λ k o → transp (λ i → Vec (p i) m) i0 x) (transp (λ i → Vec (p i) m) i0 x)
t ψ x = λ _ → transp (λ i → Vec (p i) m) i0 (hcomp {φ = ψ} (λ _ _ → x) x)
