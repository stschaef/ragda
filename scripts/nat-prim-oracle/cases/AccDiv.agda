module AccDiv where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : div-helper 0 4 17 4 ≡ 3
r1 = refl
r2 : div-helper 0 0 9 0 ≡ 9
r2 = refl
r3 : div-helper 7 4 2 3 ≡ 7
r3 = refl
r4 : div-helper 0 1 18446744073709551616 1 ≡ 9223372036854775808
r4 = refl
r5 : div-helper 0 0 0 0 ≡ 0
r5 = refl
