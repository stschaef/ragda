-- FailCopyDataNeg's shape with a strictly positive copy: accepted only if
-- the copy's argument is analysed (a Mixed fallback over-rejects).
module AccCopyDataPos where

data ⊤ : Set where
  tt : ⊤

module M (A : Set) where
  data Pair (X : Set) : Set where
    pair : A → X → Pair X

mutual
  module N = M ⊤

  G : Set → Set
  G = N.Pair

  data D : Set where
    leaf : D
    node : G D → D
