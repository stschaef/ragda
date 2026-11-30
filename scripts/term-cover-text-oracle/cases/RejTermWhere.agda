module RejTermWhere where

data ⊥ : Set where

bad : ⊥
bad = bad′
  where
  bad′ : ⊥
  bad′ = bad
