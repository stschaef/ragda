module AccLetShadowTopLevel where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

x : Nat
x = zero

g : Nat → Nat
g x = let x = suc x in x

check : g (suc zero) ≡ suc (suc zero)
check = refl
