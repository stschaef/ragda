module AccLess where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : (2147483647 < 2147483648) ≡ true
r1 = refl
r2 : (5 < 5) ≡ false
r2 = refl
r3 : (0 < 0) ≡ false
r3 = refl
r4 : (0 < 1) ≡ true
r4 = refl
r5 : (18446744073709551615 < 18446744073709551616) ≡ true
r5 = refl
r6 : (18446744073709551616 < 18446744073709551615) ≡ false
r6 = refl
