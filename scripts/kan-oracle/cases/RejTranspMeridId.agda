{-# OPTIONS --cubical #-}
module RejTranspMeridId where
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
t : (j : I) → transp (λ i → Susp (q i)) i0 (merid a j) ≡ merid a j
t j = λ _ → merid a j
