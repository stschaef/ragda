module AccInjCatchall where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
isZ : Nat → Nat → Bool
isZ zero zero = true
isZ _ _ = false
test : isZ _ _ ≡ true
test = refl
