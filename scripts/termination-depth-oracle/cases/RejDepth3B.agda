{-# OPTIONS --termination-depth=3 #-}
module RejDepth3B where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Empty : Set where

-- f → g descends by 4, g → f ascends by 3: needs termination depth >= 4.
mutual
  f : Nat → Nat
  f (suc (suc (suc (suc x)))) = g x
  f _                         = zero

  g : Nat → Nat
  g x = f (suc (suc (suc x)))
