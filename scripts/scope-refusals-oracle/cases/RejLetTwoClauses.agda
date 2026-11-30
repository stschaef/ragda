module RejLetTwoClauses where
open import Agda.Builtin.Nat
f : Nat
f = let g : Nat → Nat
        g zero    = 0
        g (suc n) = n
    in g 1
