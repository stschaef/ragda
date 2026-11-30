-- The twin of AccRecLetInstance: the field's type is `R.A rb`, i.e. `Bool`,
-- so a `Nat` is not accepted.
module RejRecLetInstanceWrong where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

record R : Set₁ where
  field
    A : Set

open R {{...}}

record S (r : R) : Set where
  instance i = r
  field f : A

rb : R
rb = record { A = Bool }

s : S rb
s = record { f = zero }
