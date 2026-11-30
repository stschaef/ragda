-- Twin of AccWithIrr: the irrelevant with-expression is bound irrelevantly,
-- so the with-clause may not use it relevantly.
module RejWithIrrUsed where

module _ (A B : Set) where

  _$_ : .(A → B) → .A → B
  f $ x with .(f x)
  ... | y = y
