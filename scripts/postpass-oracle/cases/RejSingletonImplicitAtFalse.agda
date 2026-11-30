module RejSingletonImplicitAtFalse where

record True : Set where

data False : Set where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

NonZero : Nat → Set
NonZero zero    = False
NonZero (suc _) = True

pred : (n : Nat) → {p : NonZero n} → Nat
pred zero {}
pred (suc n) = n

bad : Nat
bad = pred zero
