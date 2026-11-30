{-# OPTIONS --cubical --prop #-}
module RejHITHCompPropTarget where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

data S¹ : Set where
  base : S¹
  loop : base ≡ base

-- the target is a Prop: the hcomp clause cannot compose in it
test : (P : Prop) → P → S¹ → P
test P x base = x
test P x (loop i) = x
