module RejFunRefl where

open import Common

t : Fun 2 Bool ≡ (Bool → Nat → Bool)
t = refl
