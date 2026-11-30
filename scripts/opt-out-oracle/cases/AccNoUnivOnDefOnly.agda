module AccNoUnivOnDefOnly where
data U : Set
{-# NO_UNIVERSE_CHECK #-}
data U where
  c : Set → U
