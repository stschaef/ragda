{-# OPTIONS --safe #-}
module RejNoPositivity where

{-# NO_POSITIVITY_CHECK #-}
data D : Set where
  c : (D → D) → D
