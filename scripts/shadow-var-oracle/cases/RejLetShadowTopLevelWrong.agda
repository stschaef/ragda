module RejLetShadowTopLevelWrong where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

x : Nat
x = zero

g : Nat → Nat
g x = let x = suc x in x

check : g (suc zero) ≡ suc zero
check = refl
