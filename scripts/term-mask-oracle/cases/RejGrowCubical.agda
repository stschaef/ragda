-- A recursive call whose argument is strictly *bigger*, under `--cubical`.
--
-- Distinct from `RejSelfLoopCubical` because the call matrix here has a
-- genuine increase on the diagonal rather than an `Unknown`: it exercises the
-- criterion and the cut-off loop, not just the presence of an edge in the
-- graph.
{-# OPTIONS --cubical #-}
module RejGrowCubical where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

grow : Nat → Nat
grow zero    = zero
grow (suc n) = grow (suc (suc n))
