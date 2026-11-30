{-# OPTIONS --no-pattern-matching #-}
module RejNoPatternMatching where

data Unit : Set where
  unit : Unit

fail : Unit → Set
fail unit = Unit
