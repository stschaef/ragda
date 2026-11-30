module RejOuterAsNullary where

open import WLBase

g : Nat → Nat
g zero = 0
g n@(suc m) = z
  where
    z : Nat
    z with m + 0
    ... | zero  = n
    ... | suc k = n + k

-- n is 3 and k is 1, so 4; with m for n it would be 3.
bad : g 3 ≡ 3
bad = refl
