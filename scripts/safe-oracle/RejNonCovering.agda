{-# OPTIONS --safe #-}
module RejNonCovering where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

{-# NON_COVERING #-}
f : Nat → Nat
f zero = zero
