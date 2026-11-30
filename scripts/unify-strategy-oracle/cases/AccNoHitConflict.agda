{-# OPTIONS --cubical --with-K #-}
-- RejHitConflict's sibling without the path constructor: `base' =?= base`
-- is an ordinary Conflict, and the one clause covers.
module AccNoHitConflict where

data Bool : Set where
  true false : Bool

data S : Set where
  base base' : S

data D : S -> Set where
  d : D base
  e : D base'

g : D base -> Bool
g d = true
