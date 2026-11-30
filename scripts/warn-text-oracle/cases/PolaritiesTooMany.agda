module PolaritiesTooMany where

-- TooManyPolarities (Rules/Decl.hs:689): more occurrences in the POLARITY
-- pragma than the postulate's type has arguments.  At the postulate, with
-- the surplus counted and no frame.
postulate
  A : Set
  B : Set → Set
  C : Set → Set → Set

{-# POLARITY A ++ #-}
{-# POLARITY B ++ _ * #-}
{-# POLARITY C ++ ++ #-}

module M where
  postulate D : Set → Set
  {-# POLARITY D _ ++ #-}
