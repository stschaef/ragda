-- The floor of the whole check: a function that calls itself on exactly the
-- same argument, under `--cubical`.  No mask can make this terminate, so a
-- port that reached exit 0 here would not have a mask bug — it would have
-- stopped running the termination checker at all.
--
-- This is the case that distinguishes "the refusal was narrowed" from "the
-- refusal was deleted".
{-# OPTIONS --cubical #-}
module RejSelfLoopCubical where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

loop : Nat → Nat
loop n = loop n
