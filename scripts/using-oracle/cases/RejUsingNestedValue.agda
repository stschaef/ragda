module RejUsingNestedValue where

open import UsingBase

nest : Nat × Nat × Nat → Nat
nest t using a , b , c ← t | s ← a + b | u , v ← pair s c = u * v

-- (1 + 2) * 4 is 12; 1 + 2 * 4 would be 9, (1 + 4) * 2 would be 10.
bad : nest (1 , 2 , 4) ≡ 9
bad = refl
