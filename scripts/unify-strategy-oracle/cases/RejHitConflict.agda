{-# OPTIONS --cubical --with-K #-}
-- consOfHIT (Unify.hs:551, :674): two point constructors of a higher
-- inductive type are not disjoint -- here a path joins them -- so
-- `base' =?= base` is stuck, not a Conflict.  A Conflict would let
-- coverage drop `e` at `D base`, and the one clause would cover.
module RejHitConflict where

open import Agda.Builtin.Cubical.Path

data Bool : Set where
  true false : Bool

data S : Set where
  base base' : S
  p : base ≡ base'

data D : S -> Set where
  d : D base
  e : D base'

g : D base -> Bool
g d = true
