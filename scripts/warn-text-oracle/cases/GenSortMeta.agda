{-# OPTIONS --allow-unsolved-metas #-}
module GenSortMeta where

-- CantGeneralizeOverSorts (Pretty/Warning.hs:220): the sort metas with
-- their ranges, sorted by range.
variable
  A : _
  F : _ → _
