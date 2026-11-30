-- Twin of AccPolarityPragma: a `-` polarity is not strictly positive.
module RejPolarityPragmaNeg where

postulate
  F : Set → Set

{-# POLARITY F - #-}

data D : Set where
  c : F D → D
