-- ragda-error: NoKnownRecordWithSuchFields
-- The only record with a field `a` is private to M, so it is not in scope
-- here and findPossibleRecords must not find it.
module RejGuessOutOfScope where

open import Agda.Builtin.Nat

module M where
  private
    record R : Set where
      field a : Nat

x = record { a = 1 }
