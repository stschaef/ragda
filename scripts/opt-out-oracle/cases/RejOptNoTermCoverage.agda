{-# OPTIONS --no-termination-check #-}
module RejOptNoTermCoverage where
open import Agda.Builtin.Nat
f : Nat → Nat
f zero = f zero
