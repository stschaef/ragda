{-# OPTIONS --allow-unsolved-metas --termination-depth=2 #-}
module AccMetaOptimism where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Empty : Set where

-- Succeed/Issue1281: upstream's optimism makes the hole descend.  This port
-- keeps that order but still records the hole, so it answers 86 (OVER-REJECT),
-- never a [TerminationIssue] agda does not report.
mutual
  f : Nat → Nat
  f zero          = zero
  f (suc zero)    = zero
  f (suc (suc x)) = g x

  g : Nat → Nat
  g x = f (suc ?)
