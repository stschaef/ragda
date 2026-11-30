-- Twin of AccWithIrr: a *relevant* with-expression may not use irrelevant
-- variables.
module RejWithRel where

module _ (A B : Set) (recompute : .B → B) where

  _$_ : .(A → B) → .A → B
  f $ x with f x
  ... | y = recompute y
