module AccLit where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

g : Nat → Bool
g 5 = true
g 20 = true
g _ = false

r1 : g (2 + 3) ≡ true
r1 = refl
r2 : g (4 * 5) ≡ true
r2 = refl
r3 : g (25 - 5) ≡ true
r3 = refl
r6 : g 6 ≡ false
r6 = refl
