module RejOuterAsIndexN where

open import WLBase

-- AccOuterAs with `base` read one variable off: `suc n` instead of `suc k`.
f : Nat → Nat → Nat
f zero n = n
f base@(suc k) n = helper n
  where
  helper : Nat → Nat
  helper m with zero
  ... | zero  = base
  ... | suc x = x

bad : (k n : Nat) → f (suc k) n ≡ suc n
bad k n = refl
