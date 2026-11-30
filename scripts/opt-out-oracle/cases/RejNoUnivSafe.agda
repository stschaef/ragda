{-# OPTIONS --safe #-}
module RejNoUnivSafe where
{-# NO_UNIVERSE_CHECK #-}
data U : Set where
  c : Set → U
