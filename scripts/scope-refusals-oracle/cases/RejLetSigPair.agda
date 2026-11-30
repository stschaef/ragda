module RejLetSigPair where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
f : Nat
f = let x : Nat
        x = 1
    in x
p : f ≡ 2
p = refl
