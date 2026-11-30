module Main where
-- A generalised variable by a name it does not have.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Lib

t4 : idG {G = Nat} 4 ≡ 4
t4 = refl
