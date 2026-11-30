module Main where
-- A constructor argument by a name it does not have.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Lib

v1 : Vec Nat 1
v1 = cons {m = 0} 3 []
