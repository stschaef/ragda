{-# OPTIONS --prop #-}
-- A domain sort that becomes `Prop` by substitution makes its elements
-- definitionally equal.
module AccPropIrr where

open import Agda.Primitive
open import Agda.Builtin.Equality

data Box {l} (A : Prop l) : Set l where
  box : A → Box A

h : (l : Level) (A : Prop l) (x y : A) → box x ≡ box y
h l A x y = refl

k : (A : Prop) (x y : A) → box x ≡ box y
k = h lzero
