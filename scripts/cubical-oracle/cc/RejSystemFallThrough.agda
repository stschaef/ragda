{-# OPTIONS --cubical #-}
-- The sibling of AccSystemFallThrough: `foo i0 i1 k o` is `base`, and a
-- fall-through that reached any other answer would accept this.
module RejSystemFallThrough where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

data S : Set where
  base other : S

foo : ∀ i j k → Partial _ S
foo i j k (i = i0)(k = i1) = base
foo i j k (j = i1)         = base

testf : ∀ k (o : IsOne i1) → foo i0 i1 k o ≡ other
testf k o i = base
