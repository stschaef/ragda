module AccPlus where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : 10000 + 1 ≡ 10001
r1 = refl
r2 : 0 + 0 ≡ 0
r2 = refl
r3 : 2147483647 + 1 ≡ 2147483648
r3 = refl
r4 : 18446744073709551615 + 1 ≡ 18446744073709551616
r4 = refl
r5 : 18446744073709551616 + 18446744073709551616 ≡ 36893488147419103232
r5 = refl
