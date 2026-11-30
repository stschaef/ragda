module NoPositivityPragma where

{-# NO_POSITIVITY_CHECK #-}
data Bad : Set where
  c : (Bad → Bad) → Bad
