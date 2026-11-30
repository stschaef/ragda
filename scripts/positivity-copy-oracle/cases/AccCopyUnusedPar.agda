-- The copy's parameter X is unused; the negative-looking argument mentions
-- only the module parameter, so D is still strictly positive.
module AccCopyUnusedPar where

data ⊥ : Set where

module M (A : Set) where
  data K (X : Set) : Set where
    k : (A → ⊥) → K X

mutual
  module N = M ⊥

  data D : Set where
    leaf : D
    node : N.K D → D
