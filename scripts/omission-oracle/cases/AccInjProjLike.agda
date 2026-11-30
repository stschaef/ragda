module AccInjProjLike where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
record R : Set where
  field v : Nat
f : R → Nat → Bool
f r zero = true
f r (suc n) = false
test : f (record { v = 0 }) _ ≡ true
test = refl
