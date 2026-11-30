module AccInstanceBinderNoOutput where

data Nat : Set where
  zero : Nat

-- InstanceNoOutputTypeName is a warning: the binder is still an instance
-- argument, which can be given by hand.
f : ⦃ X : Set ⦄ → X → X
f x = x

t : Nat
t = f ⦃ Nat ⦄ zero
