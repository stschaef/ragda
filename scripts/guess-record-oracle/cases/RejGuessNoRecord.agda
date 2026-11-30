-- ragda-error: NoKnownRecordWithSuchFields
-- No record has a field `zzz`.
module RejGuessNoRecord where

open import Agda.Builtin.Nat

record R : Set where
  field a : Nat

x = record { zzz = 1 }
