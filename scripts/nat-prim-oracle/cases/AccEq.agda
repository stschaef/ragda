module AccEq where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : (2147483648 == 2147483648) ≡ true
r1 = refl
r2 : (2147483647 == 2147483648) ≡ false
r2 = refl
r3 : (0 == 0) ≡ true
r3 = refl
r4 : (18446744073709551616 == 18446744073709551616) ≡ true
r4 = refl
r5 : (18446744073709551616 == 0) ≡ false
r5 = refl
