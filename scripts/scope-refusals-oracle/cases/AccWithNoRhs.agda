module AccWithNoRhs where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
f : Nat → Nat
f n with n
... | zero  = 1
... | suc m = m
p : f 3 ≡ 2
p = refl
