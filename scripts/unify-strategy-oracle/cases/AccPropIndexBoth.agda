{-# OPTIONS --prop #-}
-- RejPropIndexConflict's sibling: with both clauses present it is accepted.
module AccPropIndexBoth where

data Bool : Set where
  true false : Bool

data P : Prop where
  a b : P

data D : P -> Set where
  da : D a
  db : D b

f : D a -> Bool
f da = true
f db = false
