-- MUST FAIL: the right-hand side of a copattern clause is checked against the
-- *field's* type, not the record's.  `fst p` must be a `Nat`; here it is a
-- `Bool`.  If the target type were not updated by `split_rest`, this would
-- slip through.
module RejBadRHS where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Bool : Set where
  true  : Bool
  false : Bool

record Pair : Set where
  no-eta-equality
  field
    fst : Nat
    snd : Nat
open Pair

p : Pair
fst p = true
snd p = zero
