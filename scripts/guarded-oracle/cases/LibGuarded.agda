{-# OPTIONS --guarded #-}
-- Helper (not a row): a module that sets the infective --guarded.
module LibGuarded where

data B : Set where
  t f : B
