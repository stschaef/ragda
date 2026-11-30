-- The generated with-function has the one clause `suc m`: zero is missing.
module RejInvertNotCovering where
open import InvBase
pred : Nat → Nat
pred n with suc m ← n = m
