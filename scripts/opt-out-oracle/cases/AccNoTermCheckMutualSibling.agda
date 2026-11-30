module AccNoTermCheckMutualSibling where
open import Agda.Builtin.Nat
mutual
  g : Nat → Nat
  g n = g n
  {-# NO_TERMINATION_CHECK #-}
  f : Nat → Nat
  f n = g n
