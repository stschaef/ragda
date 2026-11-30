module RejTerminatingInWhere where

open import Agda.Builtin.Nat

-- "Termination pragmas are ignored in where clauses" (issue #3355,
-- ConcreteToAbstract.hs:3459): the pragma is a UselessPragma warning, so
-- `loop` is still termination checked, and fails.
foo : Nat → Nat
foo n = loop n
  where
  {-# TERMINATING #-}
  loop : Nat → Nat
  loop m = loop m
