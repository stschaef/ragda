{-# OPTIONS --cubical #-}
module RejHitBoundaryMismatch where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool
data S¹ : Set where
  base : S¹
  loop : base ≡ base
-- boundary mismatch: loop i must reduce to f base at i0/i1
f : S¹ → Bool
f base = true
f (loop i) = false
