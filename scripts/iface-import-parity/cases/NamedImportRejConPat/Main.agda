module Main where
-- A named constructor pattern argument the constructor does not have.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Lib

len : {k : Nat} → Vec Nat k → Nat
len [] = 0
len (cons {m = j} _ _) = suc j
