{-# OPTIONS --cubical #-}
module RejTranspIxConsBare where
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
-- ... and not the constructor of the transported fields
t : transp (λ i → Vec (p i) (suc zero)) i0 (a ∷ [])
      ≡ (transp (λ i → p i) i0 a ∷ transp (λ i → Vec (p i) zero) i0 [])
t = λ _ → transp (λ i → p i) i0 a ∷ transp (λ i → Vec (p i) zero) i0 []
