module AccNoUnivSplitSig where
{-# NO_UNIVERSE_CHECK #-}
data U : Set
data U where
  c : Set → U
