module RejDisplayQualifiedNotInScope where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

postulate
  g : Nat → Nat

f : Nat → Nat
f n = g (h zero) module f-m where
  h : Nat → Nat
  h m = n
{-# DISPLAY g (f-m.nope _ u) = f u #-}
