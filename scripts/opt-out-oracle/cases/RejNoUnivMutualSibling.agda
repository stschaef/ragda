module RejNoUnivMutualSibling where
mutual
  {-# NO_UNIVERSE_CHECK #-}
  data U : Set where
    c : Set → U
  data V : Set where
    d : Set → V
