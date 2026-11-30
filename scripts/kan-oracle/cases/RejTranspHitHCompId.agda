{-# OPTIONS --cubical #-}
module RejTranspHitHCompId where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to transp; primHComp to hcomp; primComp to comp; primIMax to _∨_; primIMin to _∧_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
data Susp (X : Set) : Set where
  north south : Susp X
  merid : X → north ≡ south
data ∥_∥ (X : Set) : Set where
  ∣_∣ : X → ∥ X ∥
  squash : (x y : ∥ X ∥) → x ≡ y
postulate
  A B : Set
  p : A ≡ B
  q : A ≡ A
  a : A
-- ... nor the identity on a loop
t : (ψ : I) (x : Susp A) →
    transp (λ i → Susp (q i)) i0 (hcomp {φ = ψ} (λ _ _ → x) x) ≡ hcomp {φ = ψ} (λ _ _ → x) x
t ψ x = λ _ → hcomp {φ = ψ} (λ _ _ → x) x
