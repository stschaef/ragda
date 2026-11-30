{-# OPTIONS --cubical #-}
module Hf9 where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_; primHComp to hcomp; itIsOne to 1=1)

-- one face mentioning i ∧ j where i is the face variable's sibling
h1 : ∀ {ℓ} {A : Set ℓ} (a : I → A) (k i : I) → A
h1 a k i = hcomp (λ j → λ { (k = i1) → a (i ∧ j) }) (a i0)
