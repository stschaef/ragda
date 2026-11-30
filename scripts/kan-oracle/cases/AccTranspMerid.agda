{-# OPTIONS --cubical #-}
module AccTranspMerid where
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
-- a path constructor: the boundary-corrected hcomp, whose sides at j = i0/i1
-- are the transported endpoints, north and south
t : (j : I) → transp (λ i → Susp (p i)) i0 (merid a j)
            ≡ hcomp (λ k → λ { (j = i0) → north ; (j = i1) → south }) (merid (transp (λ i → p i) i0 a) j)
t j = λ _ → transp (λ i → Susp (p i)) i0 (merid a j)
