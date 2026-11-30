module AccLitBig where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- Either side of 2^31, where immediate literals end and the table begins.
r1 : 2147483647 ≡ 2147483647
r1 = refl
r2 : 2147483648 ≡ 2147483648
r2 = refl
r3 : 0 ≡ 0
r3 = refl
r4 : 4294967296 ≡ 4294967296
r4 = refl
r5 : suc 2147483647 ≡ 2147483648
r5 = refl
