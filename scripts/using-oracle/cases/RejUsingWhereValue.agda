module RejUsingWhereValue where

open import UsingBase

h : Nat × Nat → Nat
h p using x , y ← p = z
  where
  z : Nat
  z with x + y
  ... | s = s * x

-- (2 + 3) * 2 is 10; with x and y exchanged it would be 15.
bad : h (2 , 3) ≡ 15
bad = refl
