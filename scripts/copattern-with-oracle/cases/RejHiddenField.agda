module RejHiddenField where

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

-- Twin of AccHiddenField: the hidden argument is bound and used.
r : R
r .app {k} n with k
... | zero  = false
... | suc _ = true

chk : T (r .app {zero} (suc zero))
chk = tt
