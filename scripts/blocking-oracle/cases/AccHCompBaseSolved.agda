{-# OPTIONS --cubical #-}
module AccHCompBaseSolved where

open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primHComp to hcomp; primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path

refl : {A : Set} {x : A} → x ≡ x
refl {x = x} = λ _ → x

g : {A : Set} (a : A) → A → (b : A) → a ≡ b → A
g a c b _ = c

-- The base is a meta that a later argument solves; the side condition then
-- goes through and the blocked base is released.
test : {A : Set} (x : A) (i : I) → A
test {A} x i =
  let b : A ; b = _ in g {A} b
    (hcomp {φ = i ∨ ~ i} (λ j → λ { (i = i0) → x ; (i = i1) → x }) b)
    x refl
