{-# OPTIONS --cubical #-}
-- AccHoleHitBoundary without --allow-unsolved-metas.  agda: rejects.
module RejHoleHitNoFlag where
open import Agda.Builtin.Cubical.Path

data S¹ : Set where
  base : S¹
  loop : base ≡ base

example : (p : S¹) → S¹
example base = base
example (loop i) = {! !}
