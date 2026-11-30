-- Two modules up: P re-exports M publicly, M opened N privately.  nval
-- is not in scope here, but mval is.
module Main where
open import P
open import Agda.Builtin.Nat

x : Nat
x = nval
