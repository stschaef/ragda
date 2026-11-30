module AccLetPostulateUsed where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
f : Nat
f = let postulate x : Nat
    in 1
p : f ≡ 1
p = refl
