-- MUST FAIL: the postfix form of the missing-field case.
module RejPostfixMissing where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record Pair : Set where
  no-eta-equality
  field
    fst : Nat
    snd : Nat

p : Pair
p .Pair.fst = zero
