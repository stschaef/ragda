module RejMismatchAfterProj where

data Bool : Set where
  true false : Bool

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record R : Set where
  field
    app : Nat → Bool
open R

-- The with-clause's argument after the projection is not an instance of
-- the parent's `zero`.
r : Bool → R
r b .app zero with b
r b .app (suc n) | true  = true
r b .app (suc n) | false = false
r b .app (suc n) = false
