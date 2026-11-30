module AccNoUnivData where
{-# NO_UNIVERSE_CHECK #-}
data U : Set where
  c : Set → U
