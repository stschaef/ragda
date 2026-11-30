module RejValue where

data Bool : Set where
  true false : Bool

record Unit : Set where
  constructor tt

data Empty : Set where

T : Bool → Set
T true  = Unit
T false = Empty

record R : Set where
  field
    val : Bool
    oth : Bool
open R

-- Twin of AccValue: the with-clause computes `false`.
r : R
r .val with false
... | b = b
r .oth = true

chk : T (r .val)
chk = tt
