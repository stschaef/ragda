module RMBase where

-- Shared helper of the rewrite-meta-oracle rows (not a row itself).
open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public

postulate
  bla : ∀ x → x ≡ zero
  P   : Nat → Set
  p   : P zero
