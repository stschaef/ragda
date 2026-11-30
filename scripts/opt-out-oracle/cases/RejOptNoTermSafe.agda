{-# OPTIONS --safe --no-termination-check #-}
module RejOptNoTermSafe where
open import Agda.Builtin.Nat
f : Nat → Nat
f n = f n
