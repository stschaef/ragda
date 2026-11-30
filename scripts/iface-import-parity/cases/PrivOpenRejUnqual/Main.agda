-- nval is in scope in M only through a private `open import N`: not
-- exported, so not in scope here (NotInScope).
module Main where
open import M
open import Agda.Builtin.Nat

x : Nat
x = nval
