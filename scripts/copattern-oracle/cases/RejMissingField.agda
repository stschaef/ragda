-- MUST FAIL: a copattern definition that omits a field.
-- `snd p` is never defined, so `p` is not a complete inhabitant of `Pair`.
-- Accepting this is an inconsistency: `snd p` would be a stuck term at a type
-- the record claims is inhabited.  Coverage must report the missing case.
module RejMissingField where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record Pair : Set where
  no-eta-equality
  field
    fst : Nat
    snd : Nat
open Pair

p : Pair
fst p = zero
