{-# OPTIONS --safe #-}
module RejNoUniverseCheck where

{-# NO_UNIVERSE_CHECK #-}
data D : Set where
  c : Set → D
