module RejInjOpaque where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
opaque
  isZ : Nat → Bool
  isZ zero = true
  isZ (suc n) = false
P : Bool → Set
P b = b ≡ true
test : P (isZ _)
test = refl
