module RejLetShadowOuterWrong where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

f : Nat → Nat
f x = let x = suc x in x

check : f zero ≡ zero
check = refl
