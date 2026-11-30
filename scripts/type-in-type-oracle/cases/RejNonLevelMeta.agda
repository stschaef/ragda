{-# OPTIONS --type-in-type #-}
module RejNonLevelMeta where
-- A meta whose type is not Level is not touched by the Levels class:
-- it stays unsolved.
data Bool : Set where
  true false : Bool
x : Bool
x = _
