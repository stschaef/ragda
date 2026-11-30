module RejNoUnivNoPositivity where
{-# NO_UNIVERSE_CHECK #-}
data U : Set where
  c : (U → Set) → U
