module RejOtherRecord where

data Bool : Set where
  true false : Bool

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record R1 : Set where
  field
    f : Bool

record R2 : Set where
  field
    f : Bool

-- The with-clause names R2's projection under an R1.f parent.
g : Nat → R1
g n .R1.f with n
g n .R2.f | zero  = true
g n .R2.f | suc _ = false
