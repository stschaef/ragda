module Main where
-- A module parameter by a name it does not have.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Lib

t3 : Par.pick {Y = Nat} 5 {which = 0} ≡ 5
t3 = refl
