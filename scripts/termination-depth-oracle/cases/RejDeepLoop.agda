{-# OPTIONS --termination-depth=50 #-}
module RejDeepLoop where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Empty : Set where

-- A genuine loop (up 1, down 1): no depth may accept it.
mutual
  f : Nat → Empty
  f (suc x) = g (suc (suc x))
  f zero    = f zero

  g : Nat → Empty
  g (suc x) = f x
  g zero    = g zero

absurd : Empty
absurd = f zero
