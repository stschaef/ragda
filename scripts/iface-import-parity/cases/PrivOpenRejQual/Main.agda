-- M.nval: N's name is not part of M's exported scope.
module Main where
import M
open import Agda.Builtin.Nat

x : Nat
x = M.nval
