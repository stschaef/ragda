module RejInstanceBinderThenError where

data Nat : Set where
  zero : Nat

f : ⦃ X : Set ⦄ → Nat
f = zero

-- The check goes on after the warning.
t : Nat
t = Nat
