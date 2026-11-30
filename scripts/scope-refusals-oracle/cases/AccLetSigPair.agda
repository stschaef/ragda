module AccLetSigPair where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
f : Nat
f = let x : Nat
        x = 1
    in x
p : f ≡ 1
p = refl
