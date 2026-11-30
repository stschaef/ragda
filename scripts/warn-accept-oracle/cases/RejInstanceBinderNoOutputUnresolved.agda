module RejInstanceBinderNoOutputUnresolved where

data Nat : Set where
  zero : Nat

f : ⦃ X : Set ⦄ → Nat
f = zero

-- The warning says the argument is never found by instance search; it is not.
t : Nat
t = f
