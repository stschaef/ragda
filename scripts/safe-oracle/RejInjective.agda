{-# OPTIONS --safe #-}
module RejInjective where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

f : Nat → Nat
f zero    = zero
f (suc n) = suc (f n)
{-# INJECTIVE f #-}
