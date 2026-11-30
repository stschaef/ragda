{-# OPTIONS --cubical #-}
module AccTranspIxConsFace where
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
t : (ψ : I) → transp (λ i → Vec (p i) (suc zero)) i0 (a ∷ [])
            ≡ transp (λ i → Vec (p i) (suc zero)) (ψ ∧ i0) (a ∷ transp (λ _ → Vec A zero) i1 [])
t ψ = λ _ → transp (λ i → Vec (p i) (suc zero)) i0 (a ∷ [])
