-- A looping function in the same block, applied in a constructor type
-- where D does not occur.  Unfolding it while normalising the constructor
-- telescope never terminates; upstream does not unfold it there
-- (Rules/Decl.hs mutualChecks drops UnconfirmedReductions).
module AccNonTermUnfoldUnused where

data ⊤ : Set where
  tt : ⊤

mutual
  {-# NON_TERMINATING #-}
  loop : Set → Set
  loop X = loop X

  data D : Set where
    leaf : D
    node : (loop ⊤ → ⊤) → D → D
