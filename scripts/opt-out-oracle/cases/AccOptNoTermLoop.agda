{-# OPTIONS --no-termination-check #-}
module AccOptNoTermLoop where
open import Agda.Builtin.Nat
f : Nat → Nat
f n = f n
