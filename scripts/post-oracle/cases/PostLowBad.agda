module PostLowBad where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data ⊥ : Set where

bad : ⊥
bad = zero
