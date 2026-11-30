module Main where
-- A record expression with a field the record does not have.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Lib

p : Pair Nat Nat
p = record { snd = 2 ; fsst = 1 }
