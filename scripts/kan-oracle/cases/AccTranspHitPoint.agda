{-# OPTIONS --cubical #-}
module AccTranspHitPoint where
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
-- a HIT's point constructor: its fields transported (defineConClause, null boundary)
t : transp (λ i → ∥ p i ∥) i0 ∣ a ∣ ≡ ∣ transp (λ i → p i) i0 a ∣
t = λ _ → ∣ transp (λ i → p i) i0 a ∣
