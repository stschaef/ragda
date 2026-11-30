{-# OPTIONS --cubical #-}
module RejTranspSquashNoCorrection where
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
-- a path constructor with recursive fields: corrected, so not the bare constructor
t : (x y : ∥ A ∥) (j : I) → transp (λ i → ∥ p i ∥) i0 (squash x y j)
      ≡ squash (transp (λ i → ∥ p i ∥) i0 x) (transp (λ i → ∥ p i ∥) i0 y) j
t x y j = λ _ → squash (transp (λ i → ∥ p i ∥) i0 x) (transp (λ i → ∥ p i ∥) i0 y) j
