{-# OPTIONS --no-occurrence-analysis #-}
module RejOffNegative where

data ⊥ : Set where

data Bad : Set where
  c : (Bad → ⊥) → Bad
