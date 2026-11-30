module AccMod where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : mod-helper 0 4 17 4 ≡ 2
r1 = refl
r2 : mod-helper 1 4 2 3 ≡ 3
r2 = refl
r3 : mod-helper 0 0 9 0 ≡ 0
r3 = refl
r4 : mod-helper 0 2147483648 18446744073709551617 2147483648 ≡ 5
r4 = refl
