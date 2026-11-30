{-# OPTIONS --allow-unsolved-metas #-}
module AccGenSortMeta where

-- CantGeneralizeOverSorts (Generalize.hs:353) is a warning: the sort metas of
-- the variables' types stay open and the declaration is accepted.
variable
  A : _
  F : _ → _
