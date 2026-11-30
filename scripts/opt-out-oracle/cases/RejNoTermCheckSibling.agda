module RejNoTermCheckSibling where
open import Agda.Builtin.Nat
{-# NO_TERMINATION_CHECK #-}
f : Nat → Nat
f n = f n
g : Nat → Nat
g n = g n
