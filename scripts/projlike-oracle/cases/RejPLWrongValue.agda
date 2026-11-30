module RejPLWrongValue where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record P (A : Set) (n : Nat) : Set where
  constructor mk
  field the : A
open P

get : (A : Set) (n : Nat) → P A n → A
get A n p = the p

-- Reduction must pick the principal argument, not a dropped parameter.
bad : get Bool 3 (mk true) ≡ false
bad = refl
