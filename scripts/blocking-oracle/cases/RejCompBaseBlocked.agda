{-# OPTIONS --cubical #-}
module RejCompBaseBlocked where

open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primComp to comp; primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path

refl : {A : Set} {x : A} → x ≡ x
refl {x = x} = λ _ → x

f : {A : Set} (a b : A) → a ≡ b → A
f a b _ = a

-- The base `_` is only determined through the application: the side
-- condition  (λ _ → ?m) = u i0 : Partial φ A  stays blocked on ?m, the
-- argument becomes a blocked twin, and `refl` solves the twin, never ?m.
test : {A : Set} (x : A) (i : I) → A
test {A} x i =
  f (comp (λ _ → A) {φ = i ∨ ~ i} (λ j → λ { (i = i0) → x ; (i = i1) → x }) _)
    (comp (λ _ → A) {φ = i ∨ ~ i} (λ j → λ { (i = i0) → x ; (i = i1) → x }) x)
    refl
