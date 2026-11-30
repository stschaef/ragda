-- tag: UnsolvedInteractionMetas
module RejUnsolvedHole where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

x : Nat
x = suc ?
