{-# OPTIONS --cubical #-}
module AccTranspCopatternRecord where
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
record R (X : Set) : Set where
  no-eta-equality
  field x : X
open R
t : (r : R (B i0)) → x (transp (λ i → R (B i)) i0 r) ≡ transp (λ i → B i) i0 (x r)
t r = refl
