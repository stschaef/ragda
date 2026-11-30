{-# OPTIONS --cubical #-}
module RejFibSplitMetaUnsolved where

-- The codomain meta is never solved: the postponed split stays an
-- unsolved constraint and the module is rejected.
data Unit : Set where
  unit : Unit

data S : SSet where
  s : S

f : (x : Unit) → _
f unit = s
