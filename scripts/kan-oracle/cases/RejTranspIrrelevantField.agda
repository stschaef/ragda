{-# OPTIONS --cubical #-}
module RejTranspIrrelevantField where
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
-- an irrelevant field without --irrelevant-projections: emptyCompKit, stuck
record R (X : Set) : Set where
  field
    .z : A
    y : X
open R
t : (r : R (B i0)) → y (transp (λ i → R (B i)) i0 r) ≡ transp (λ i → B i) i0 (y r)
t r = refl
