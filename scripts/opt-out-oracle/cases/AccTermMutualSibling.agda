module AccTermMutualSibling where
open import Agda.Builtin.Nat
mutual
  {-# TERMINATING #-}
  f : Nat → Nat
  f n = g n
  g : Nat → Nat
  g n = g n
