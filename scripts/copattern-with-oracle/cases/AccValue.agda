module AccValue where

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

-- The with-clause under a postfix copattern must compute the right field.
r : R
r .val with true
... | b = b
r .oth = false

chk : T (r .val)
chk = tt
