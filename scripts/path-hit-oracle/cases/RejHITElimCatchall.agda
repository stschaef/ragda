{-# OPTIONS --cubical #-}
module RejHITElimCatchall where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

-- a non-confluent eliminator through a catch-all: agda rejects
data S¹ : Set where
  base : S¹
  loop : base ≡ base

data Bool : Set where
  true false : Bool

f : S¹ → Bool
f base = true
f x = false
