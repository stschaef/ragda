{-# OPTIONS --prop #-}
-- The same with `Set l`: elements are not definitionally equal.
module RejSetNotIrr where

open import Agda.Primitive
open import Agda.Builtin.Equality

h : (l : Level) (A : Set l) (x y : A) → x ≡ y
h l A x y = refl
