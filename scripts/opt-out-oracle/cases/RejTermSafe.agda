{-# OPTIONS --safe #-}
module RejTermSafe where
open import Agda.Builtin.Nat
{-# TERMINATING #-}
f : Nat → Nat
f n = f n
