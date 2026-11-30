{-# OPTIONS --cubical #-}
module FacePlain where

-- The twin: plain face constraints, no warning.
open import Agda.Primitive.Cubical

data S : Set where
  base : S

foo : ∀ i j → Partial _ S
foo i j (i = i0) (j = i1) = base

bar : ∀ i → Partial _ S
bar i (i = i0) = base
