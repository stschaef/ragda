module RejLetInterleaved where
open import Agda.Builtin.Nat
f : Nat
f = let x : Nat
        y : Nat
        x = 1
        y = 2
    in x
