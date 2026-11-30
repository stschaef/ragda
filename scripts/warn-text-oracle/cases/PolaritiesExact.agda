module PolaritiesExact where

-- The twin of PolaritiesTooMany: no pragma gives more occurrences than
-- there are arguments.
postulate
  A : Set
  B : Set → Set
  C : Set → Set → Set

{-# POLARITY B ++ #-}
{-# POLARITY C ++ ++ #-}

module M where
  postulate D : Set → Set
  {-# POLARITY D _ #-}
