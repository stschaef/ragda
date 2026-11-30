{-# OPTIONS --cubical --allow-unsolved-metas #-}
-- As AccHoleHitTwoBlocks, but the later block with a hole also loops; the
-- live boundary faces must not hide its call.  agda: [TerminationIssue].
module RejHoleHitThenLoop where
open import Agda.Builtin.Cubical.Path

data S¹ : Set where
  base : S¹
  loop : base ≡ base

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Empty : Set where

example : (p : S¹) → S¹
example base = base
example (loop i) = {! !}

h : Nat → Empty
h zero = {! !}
h (suc n) = h (suc n)

bad : Empty
bad = h (suc zero)
