{-# OPTIONS --cubical #-}
module AccTranspDataDependent where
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
-- a dependent field: its line is the filler of the field before it
postulate
  A' : I → Set
  B' : (i : I) → A' i → Set
t : (a : A' i0) (b : B' i0 a) →
    transp (λ i → D (A' i) (B' i)) i0 (c a b)
      ≡ c (transp (λ i → A' i) i0 a) (transp (λ i → B' i (transp (λ j → A' (i ∧ j)) (~ i ∨ i0) a)) i0 b)
t a b = refl
