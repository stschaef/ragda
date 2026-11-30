module RejNoUnivSibling where
{-# NO_UNIVERSE_CHECK #-}
data U : Set where
  c : Set → U
data V : Set where
  c : Set → V
