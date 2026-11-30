{-# OPTIONS --termination-depth=1 #-}
module RejDepth1 where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Empty : Set where

-- f → g descends by 2, g → f ascends by 1: needs termination depth >= 2.
mutual
  f : Nat → Nat
  f zero          = zero
  f (suc zero)    = zero
  f (suc (suc x)) = g x

  g : Nat → Nat
  g x = f (suc x)
