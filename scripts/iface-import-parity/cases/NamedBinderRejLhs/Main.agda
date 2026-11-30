module Main where
-- The LHS twin: `T`'s domain is named `x`, binding `y`.
open import Agda.Builtin.Nat
open import Lib

k : T
k {y = n} = n
