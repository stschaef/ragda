{-# OPTIONS --cubical #-}
module Hf8 where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_; primHComp to hcomp; itIsOne to 1=1)

-- two faces, constant bodies
h0 : ∀ {ℓ} {A : Set ℓ} (a : I → A) (k i : I) → A
h0 a k i = hcomp (λ j → λ { (k = i1) → a i0 ; (i = i0) → a i0 }) (a i0)
