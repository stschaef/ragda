module Main where
-- `y` is f's bound variable, not its argument name: agda says
-- [WrongNamedArgument] (possible arguments: x).
open import Agda.Builtin.Nat
open import Lib

bad : Nat
bad = f {y = 3}
