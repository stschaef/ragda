module AccAmbiguous where

data Bool : Set where
  true false : Bool

record Unit : Set where
  constructor tt

data Empty : Set where

T : Bool → Set
T true  = Unit
T false = Empty

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record R1 : Set where
  field
    f : Bool
open R1

record R2 : Set where
  field
    f : Bool
open R2

-- Issue #2360: the with-clause's ambiguous `f` is disambiguated to the
-- parent's projection.
g : Nat → R1
g n .f with n
g n .f | zero  = true
g n .f | suc _ = true

chk : T (R1.f (g zero))
chk = tt
