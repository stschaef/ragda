{-# OPTIONS --cubical #-}
module RejTranspListConstId where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to transp; primHComp to hcomp; primComp to comp; primIMax to _∨_; primIMin to _∧_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.List
postulate
  A : Set
  B : I → Set
refl : ∀ {ℓ} {X : Set ℓ} {x : X} → x ≡ x
refl {x = x} = λ _ → x
data D (X : Set) (Y : X → Set) : Set where
  c : (x : X) → Y x → D X Y
-- transport over a constant parameterised data type is not the identity: the
-- must-fail for "parameterised data is a constant type"
t : (x : A) → transp (λ _ → List A) i0 (x ∷ []) ≡ (x ∷ [])
t x = refl
