{-# OPTIONS --cubical #-}
module AccTranspHitHComp where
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
-- a HIT's hcomp clause: trD δ φ (hcomp u u0) = hcomp (λ k o → trD δ φ (u k o)) (trD δ φ u0)
t : (ψ : I) (x : Susp A) →
    transp (λ i → Susp (p i)) i0 (hcomp {φ = ψ} (λ _ _ → x) x)
      ≡ hcomp {φ = ψ} (λ k o → transp (λ i → Susp (p i)) i0 x) (transp (λ i → Susp (p i)) i0 x)
t ψ x = λ _ → transp (λ i → Susp (p i)) i0 (hcomp {φ = ψ} (λ _ _ → x) x)
