module RejOuterAsValue where

open import WLBase

g : Nat → Nat → Nat
g zero n = n
g base@(suc k) n = helper n
  where
  helper : Nat → Nat
  helper m with m + m
  ... | zero  = base
  ... | suc x = x + base

-- 3 + 5 is 8; with k for base it would be 7, with m for base 5.
bad : g 5 2 ≡ 7
bad = refl
