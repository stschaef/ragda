module RejInjTwoSame where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
f : Nat → Bool
f zero = true
f (suc zero) = true
f (suc (suc n)) = false
test : f _ ≡ true
test = refl
