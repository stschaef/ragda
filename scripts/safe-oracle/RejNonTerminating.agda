{-# OPTIONS --safe #-}
module RejNonTerminating where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

{-# NON_TERMINATING #-}
loop : Nat → Nat
loop n = loop n
