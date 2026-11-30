-- ragda-error: NotStrictlyPositive
-- FailCopyDataNeg for a record copy (the recClause branch), with G applied
-- rather than eta-reduced.
module FailCopyRecordNeg where

data ⊥ : Set where

module M (A : Set) where
  record Neg (X : Set) : Set where
    constructor mk
    field un : X → A

mutual
  module N = M ⊥

  G : Set → Set
  G X = N.Neg X

  data D : Set where
    lam : G D → D
