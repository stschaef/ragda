module AccInjLiteral where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
isZ : Nat → Bool
isZ 3 = true
isZ _ = false
test : isZ _ ≡ true
test = refl
