-- On a variable primForce is stuck: `f x` is not its value by refl.
module RejForceVar where
open import Agda.Builtin.Strict
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

t : (x : Nat) → primForce x suc ≡ suc x
t x = refl
