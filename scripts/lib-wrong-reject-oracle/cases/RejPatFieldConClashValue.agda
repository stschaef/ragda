-- Twin of AccPatFieldConClash: `zero` in the pattern is the constructor,
-- so `pred zero` is `suc (suc zero)`, not `zero`.
module RejPatFieldConClashValue where

open import Agda.Builtin.Equality

module D where
  data Nat : Set where
    zero : Nat
    suc  : Nat → Nat

open D using (Nat)

record R : Set where
  field zero : Nat → Nat

open D

module M (r : R) where
  open R r

  pred : Nat → Nat
  pred zero    = suc (suc D.zero)
  pred (suc n) = n

r : R
r = record { zero = λ n → n }

check₀ : M.pred r D.zero ≡ D.zero
check₀ = refl
