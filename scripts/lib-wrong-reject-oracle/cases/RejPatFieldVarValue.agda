-- Twin of AccPatFieldConClash: a field name alone in a pattern binds a
-- variable, so `id′ (suc zero)` is `suc zero`, not `zero`.
module RejPatFieldVarValue where

open import Agda.Builtin.Equality

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record R : Set where
  field one : Nat

module N (r : R) where
  open R r

  id′ : Nat → Nat
  id′ one = one

r : R
r = record { one = zero }

check₂ : N.id′ r (suc zero) ≡ zero
check₂ = refl
