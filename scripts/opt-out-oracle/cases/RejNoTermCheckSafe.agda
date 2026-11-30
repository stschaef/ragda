{-# OPTIONS --safe #-}
module RejNoTermCheckSafe where
open import Agda.Builtin.Nat
{-# NO_TERMINATION_CHECK #-}
f : Nat → Nat
f n = f n
