module AccTimes where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : 0 * 5 ≡ 0
r1 = refl
r2 : 6 * 7 ≡ 42
r2 = refl
r3 : 65536 * 32768 ≡ 2147483648
r3 = refl
r4 : 4294967296 * 4294967296 ≡ 18446744073709551616
r4 = refl
