-- An eta-reduced function in the block: preprocessMutuals takes its arity
-- from the eta-expanded clause (1, not 0), so `G D` is analysed through
-- M.Pair's argument rather than read as Mixed.
module AccEtaReducedArity where

data ⊤ : Set where
  tt : ⊤

module M (A : Set) where
  data Pair (X : Set) : Set where
    pair : A → X → Pair X

mutual
  G : Set → Set
  G = M.Pair ⊤

  data D : Set where
    leaf : D
    node : G D → D
