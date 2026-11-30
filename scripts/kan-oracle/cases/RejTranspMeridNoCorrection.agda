{-# OPTIONS --cubical #-}
module RejTranspMeridNoCorrection where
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
-- ... which is not the bare constructor (the boundary correction is there)
t : (j : I) → transp (λ i → Susp (p i)) i0 (merid a j) ≡ merid (transp (λ i → p i) i0 a) j
t j = λ _ → merid (transp (λ i → p i) i0 a) j
