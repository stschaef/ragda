module AccTermWhere where
open import Agda.Builtin.Nat
{-# TERMINATING #-}
f : Nat → Nat
f n = h n
  where
  h : Nat → Nat
  h m = h m
