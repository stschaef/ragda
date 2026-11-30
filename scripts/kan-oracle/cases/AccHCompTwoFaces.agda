{-# OPTIONS --cubical #-}
module AccHCompTwoFaces where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to transp; primHComp to hcomp; primComp to comp; primIMax to _∨_; primIMin to _∧_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
postulate
  A : Set
  a : A
  B : I → Set
  C : Set
refl : ∀ {ℓ} {X : Set ℓ} {x : X} → x ≡ x
refl {x = x} = λ _ → x
-- census B1: hfill's two-face system (Agda.Builtin.Cubical.HCompU's Helpers.hfill)
h0 : (a : I → A) (k i : I) → A
h0 a k i = hcomp (λ j → λ { (k = i1) → a i0 ; (i = i0) → a i0 }) (a i0)
t : (a : I → A) (k : I) → h0 a k i0 ≡ a i0
t a k = refl
