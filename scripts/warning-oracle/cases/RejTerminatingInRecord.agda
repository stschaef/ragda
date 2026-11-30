module RejTerminatingInRecord where

open import Agda.Builtin.Nat

-- "Termination pragmas are ignored in record definitions" (issue #3008).
record R : Set where
  field n : Nat
  {-# TERMINATING #-}
  loop : Nat → Nat
  loop m = loop m
