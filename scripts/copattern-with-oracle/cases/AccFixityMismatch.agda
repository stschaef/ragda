module AccFixityMismatch where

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

-- Issue #1963: a prefix with-clause under a postfix parent is only a warning.
r : R
r .R.val with true
R.val r | b = b

chk : T (R.val r)
chk = tt
