module RejOwnUsingWith where

open import WLBase

w : Nat × Nat → Nat → Nat
w p n using a , b ← p with zero
... | zero  = b + n
... | suc x = a

bad : (p : Nat × Nat) (n : Nat) → w p n ≡ fst p + n
bad p n = refl
