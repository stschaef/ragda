-- FailCopyRecordNeg's shape with a strictly positive record copy.
module AccCopyRecordPos where

data ⊤ : Set where
  tt : ⊤

module M (A : Set) where
  record Box (X : Set) : Set where
    constructor box
    field unbox : A → X

mutual
  module N = M ⊤

  G : Set → Set
  G X = N.Box X

  data D : Set where
    leaf : D
    node : G D → D
