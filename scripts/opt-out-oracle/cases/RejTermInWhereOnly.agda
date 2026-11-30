module RejTermInWhereOnly where
open import Agda.Builtin.Nat
f : Nat → Nat
f n = f (h n)
  where
  {-# TERMINATING #-}
  h : Nat → Nat
  h m = h m
