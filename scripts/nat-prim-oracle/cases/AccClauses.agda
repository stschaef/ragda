module AccClauses where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : {n : Nat} → 0 + n ≡ n
r1 = refl
r2 : {n : Nat} → 3 + n ≡ suc (suc (suc n))
r2 = refl
r3 : {n : Nat} → suc n + 2 ≡ suc (n + 2)
r3 = refl
r4 : {n : Nat} → (zero == suc n) ≡ false
r4 = refl
