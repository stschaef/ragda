{-# OPTIONS --cubical #-}
module RejTranspFamilyBlocked where

open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to transp)
open import Agda.Builtin.Cubical.Path

refl : {A : Set} {x : A} → x ≡ x
refl {x = x} = λ _ → x

f : {A : Set} (a b : A) → a ≡ b → A
f a b _ = a

-- The family `_` is only determined through the application: the side
-- condition  i ⊢ ?F = λ _ → ?F i0  stays blocked on ?F, the family argument
-- becomes a blocked twin, and `refl` solves the twin, never ?F.
test : {A : Set} (x : A) (i : I) → A
test {A} x i = f (transp _ i x) (transp (λ _ → A) i x) refl
