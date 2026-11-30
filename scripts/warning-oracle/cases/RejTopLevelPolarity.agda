{-# OPTIONS --polarity #-}
module RejTopLevelPolarity where

-- A polarity annotation on a top-level definition: TopLevelPolarity, which
-- is in errorWarnings (Rules/Decl.hs:618).
postulate
  @++ A : Set
