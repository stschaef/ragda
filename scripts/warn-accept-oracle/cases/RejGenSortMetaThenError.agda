{-# OPTIONS --allow-unsolved-metas #-}
module RejGenSortMetaThenError where

variable
  A : _

data Nat : Set where
  zero : Nat

-- The check goes on after the warning.
t : Nat
t = Nat
