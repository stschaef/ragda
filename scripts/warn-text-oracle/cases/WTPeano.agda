{-# OPTIONS --cubical-compatible #-}
module WTPeano where

-- Helper (not a row): a module to import under another name.
data ℕ : Set where
  ze : ℕ
  su : ℕ → ℕ
