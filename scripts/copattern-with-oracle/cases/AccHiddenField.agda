module AccHiddenField where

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

record R : Set where
  field
    app : {k : Nat} → Nat → Bool
open R

-- Issue #1791: the field's type starts with a hidden binder, so implicit
-- patterns are inserted after the projection.
r : R
r .app n with n
... | zero  = true
... | suc _ = true

chk : T (r .app {zero} (suc zero))
chk = tt
