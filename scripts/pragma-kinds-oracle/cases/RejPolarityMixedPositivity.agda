module RejPolarityMixedPositivity where
postulate
  F : Set → Set
{-# POLARITY F * #-}
data D : Set where
  c : F D → D
