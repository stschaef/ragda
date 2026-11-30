-- It fires, and to f x, not to x.
module RejForceWrongValue where
open import Agda.Builtin.Strict
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

t : primForce 3 suc ≡ 3
t = refl
