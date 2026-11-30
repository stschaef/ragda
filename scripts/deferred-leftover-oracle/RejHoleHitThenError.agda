{-# OPTIONS --cubical --allow-unsolved-metas #-}
-- Boundary faces carried on, then a hard type error.  agda: rejects.
module RejHoleHitThenError where
open import Agda.Builtin.Cubical.Path

data S¹ : Set where
  base : S¹
  loop : base ≡ base

data Nat : Set where
  zero : Nat

example : (p : S¹) → S¹
example base = base
example (loop i) = {! !}

wrong : S¹
wrong = zero
