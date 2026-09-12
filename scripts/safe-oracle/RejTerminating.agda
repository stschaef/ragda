{-# OPTIONS --safe #-}
module RejTerminating where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

{-# TERMINATING #-}
loop : Nat → Nat
loop n = loop n
