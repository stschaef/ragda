module AccLetFunShadow where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

h : (Nat → Nat) → Nat → Nat
h f n = let f m = f (f m) in f n

check : h suc zero ≡ suc (suc zero)
check = refl
