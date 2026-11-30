{-# OPTIONS --cubical #-}
-- `AccOccursReduct` with a path that does not reduce: `P (p @ i)` really
-- depends on `i`, so `_X` (created outside `i`) has no solution.
module RejOccursNoReduct where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

postulate
  A : Set
  a b : A
  p : a ≡ b
  P : A → Set
  u : (i : I) → P (p i)

c : {X : Set} → (I → X) → Set
c {X} _ = X

test : Set
test = c u
