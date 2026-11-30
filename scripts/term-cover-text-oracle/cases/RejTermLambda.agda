-- expect: bare
-- A call under a binder: not printed.
module RejTermLambda where

open import Agda.Builtin.Nat

f : Nat → Nat → Nat
f n = λ m → f m n
