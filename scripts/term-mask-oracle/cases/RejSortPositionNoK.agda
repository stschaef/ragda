-- The must-fail twin of `AccSortPositionNoK`: same two-argument shape, same
-- masked `Set` in position one, but the recursion *grows* the unmasked
-- argument instead of shrinking it.
--
-- This is what stops `AccSortPositionNoK` from being passed by a port that
-- simply stopped running the termination checker: the two files differ in one
-- token (`y` against `c (c y)`) and must get opposite verdicts.
{-# OPTIONS --without-K #-}
module RejSortPositionNoK where

data D : Set where
  nil : D
  c   : D → D

g : Set → D → D
g X nil   = nil
g X (c y) = g X (c (c y))
