module RejFixityMismatch where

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

-- Twin of AccFixityMismatch: the warning must not hide the wrong value.
r : R
r .R.val with false
R.val r | b = b

chk : T (R.val r)
chk = tt
