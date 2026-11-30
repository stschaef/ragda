module RejRefinedTwo where

open import WLBase

h₂ : Nat → Nat → Nat
h₂ zero n = n
h₂ base@(suc k) n = helper n
  where
  helper : Nat → Nat
  helper m with zero
  ... | suc x = x
  ... | zero with zero
  ...   | zero  = base + m
  ...   | suc y = y

-- `base + m` is `suc k + n`, not `suc n + n` or `suc k + k`.
bad : (k n : Nat) → h₂ (suc k) n ≡ suc (n + n)
bad k n = refl
