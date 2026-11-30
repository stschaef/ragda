module RejPolarityMultiple where
postulate
  F : Set → Set
{-# POLARITY F ++ #-}
{-# POLARITY F _ #-}
