{-# OPTIONS --polarity #-}
module Polarity where

data D (@++ A : Set) : Set where
  c : A → D A
