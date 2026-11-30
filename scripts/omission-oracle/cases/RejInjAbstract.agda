module RejInjAbstract where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
abstract
  isZ : Nat → Bool
  isZ zero = true
  isZ (suc n) = false
test : isZ _ ≡ true
test = refl
