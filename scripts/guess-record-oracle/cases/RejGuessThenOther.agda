-- ragda-error: UnequalTypes
-- The record expression is checked first, against the meta A: the guess
-- commits A := R through `coerce`, and `true : R` then fails.  Without the
-- coerce, A would be solved to Bool by the second argument and a record
-- value would be accepted as a Bool.
module RejGuessThenOther where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

record R : Set where
  field a : Nat

g : {A : Set} → A → A → A
g x _ = x

y : Bool
y = g (record { a = 1 }) true
