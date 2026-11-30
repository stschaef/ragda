module Main where
-- A constructor parameter by a name it does not have.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Lib

v2 : Vec Nat 1
v2 = cons {B = Nat} {n = 0} 3 []
