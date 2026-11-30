module AccMinus where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : 5 - 7 ≡ 0
r1 = refl
r2 : 7 - 5 ≡ 2
r2 = refl
r3 : 0 - 0 ≡ 0
r3 = refl
r4 : 0 - 3 ≡ 0
r4 = refl
r5 : 2147483648 - 1 ≡ 2147483647
r5 = refl
r6 : 18446744073709551616 - 1 ≡ 18446744073709551615
r6 = refl
r7 : 5 - 18446744073709551616 ≡ 0
r7 = refl
