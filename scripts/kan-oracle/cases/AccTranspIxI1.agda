{-# OPTIONS --cubical #-}
module AccTranspIxI1 where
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
-- φ = i1 is the identity at any family
t : (v : Vec A m) → transp (λ i → Vec A m) i1 v ≡ v
t v = λ _ → v
