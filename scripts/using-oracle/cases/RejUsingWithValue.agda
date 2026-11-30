module RejUsingWithValue where

open import UsingBase

f : Nat × Nat → Bool → Nat
f p b using x , y ← p with b
... | true  = x
... | false = y

bad : f (3 , 5) false ≡ 3
bad = refl
