-- M.secret is private to M.
module Main where
import M
open import Agda.Builtin.Nat

x : Nat
x = M.secret
