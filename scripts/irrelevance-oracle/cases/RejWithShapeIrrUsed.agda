-- Twin of AccWithIrr's shape-irrelevant half: the with-expression is bound
-- shape-irrelevantly, so the with-clause may not use it relevantly.
module RejWithShapeIrrUsed where

module _ (A B : Set) where

  _$_ : ..(A → B) → ..A → B
  f $ x with ..(f x)
  ... | y = y
