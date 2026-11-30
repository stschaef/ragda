module RejOptNoTermInBody where
{-# OPTIONS --no-termination-check #-}
open import Agda.Builtin.Nat
f : Nat → Nat
f n = f n
