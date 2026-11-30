module RejTermSibling where
open import Agda.Builtin.Nat
{-# TERMINATING #-}
f : Nat → Nat
f n = f n
g : Nat → Nat
g n = g n
