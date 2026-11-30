module AccTerminatingInWhere where

open import Agda.Builtin.Nat

-- The twin: an ignored pragma on a function that terminates anyway is only
-- a UselessPragma warning.
foo : Nat → Nat
foo n = go n
  where
  {-# TERMINATING #-}
  go : Nat → Nat
  go zero    = zero
  go (suc m) = go m
