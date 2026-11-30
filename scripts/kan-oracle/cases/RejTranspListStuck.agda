{-# OPTIONS --cubical #-}
module RejTranspListStuck where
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
-- a neutral base stays stuck
t : (xs : List (B i0)) → transp (λ i → List (B i)) i0 xs ≡ transp (λ i → List (B i)) i0 (transp (λ _ → List (B i0)) i0 xs)
t xs = refl
