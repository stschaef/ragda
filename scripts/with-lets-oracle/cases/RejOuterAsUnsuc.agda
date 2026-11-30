module RejOuterAsUnsuc where

open import WLBase

-- `base` is `suc k`, not `k`.
f : Nat → Nat → Nat
f zero n = n
f base@(suc k) n = helper n
  where
  helper : Nat → Nat
  helper m with zero
  ... | zero  = base
  ... | suc x = x

bad : (k n : Nat) → f (suc k) n ≡ k
bad k n = refl
