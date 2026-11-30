{-# OPTIONS --cubical --allow-unsolved-metas #-}
-- 1lab Talks.Topos2024's shape: the second hole's block is
-- termination-checked while the first hole's boundary faces are live.
-- agda: accepts.
module AccHoleHitTwoBlocks where
open import Agda.Builtin.Cubical.Path

data S¹ : Set where
  base : S¹
  loop : base ≡ base

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

example : (p : S¹) → S¹
example base = base
example (loop i) = {! !}

example' : (p : S¹) → Nat → S¹
example' base x = base
example' (loop i) x = {!   !}

count : Nat → Nat
count zero = {! !}
count (suc n) = count n
