module Positivity where

data Bad : Set where
  c : (Bad → Bad) → Bad
