{-# OPTIONS --safe #-}
module PostSafeLow where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat
