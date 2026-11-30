module AccFunRefl where

open import Common

t : Fun 2 Bool ≡ (Bool → Bool → Bool)
t = refl
