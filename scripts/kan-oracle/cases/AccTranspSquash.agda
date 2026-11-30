{-# OPTIONS --cubical #-}
module AccTranspSquash where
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
-- ... but the corrected hcomp, whose sides are the transported endpoints
t : (x y : ∥ A ∥) (j : I) → transp (λ i → ∥ p i ∥) i0 (squash x y j)
      ≡ hcomp (λ k → λ { (j = i0) → transp (λ i → ∥ p (i ∨ ~ k) ∥) (~ k) (transp (λ i → ∥ p (i ∧ ~ k) ∥) k x)
                       ; (j = i1) → transp (λ i → ∥ p (i ∨ ~ k) ∥) (~ k) (transp (λ i → ∥ p (i ∧ ~ k) ∥) k y) })
              (squash (transp (λ i → ∥ p i ∥) i0 x) (transp (λ i → ∥ p i ∥) i0 y) j)
t x y j = λ _ → transp (λ i → ∥ p i ∥) i0 (squash x y j)
