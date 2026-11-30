-- Twin of AccPatFieldConClash: a field is not constructor-like, so applied
-- to an argument in a pattern it is not a pattern at all.
module RejPatFieldApplied where

open import Agda.Builtin.Equality

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record R : Set where
  field one : Nat → Nat

module N (r : R) where
  open R r

  f : Nat → Nat
  f (one n) = n
