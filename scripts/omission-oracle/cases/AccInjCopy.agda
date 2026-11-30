module AccInjCopy where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
module M (A : Set) where
  isZ : Nat → Bool
  isZ zero = true
  isZ (suc n) = false
module N = M ⊤
test : N.isZ _ ≡ true
test = refl
