module AccOuterAsNullary where

open import WLBase

-- test/Succeed/WithLeftLet's f₅: the `where` function has no patterns, so its
-- clause shares the enclosing clause's checkpoint.  The enclosing clause's
-- as-binding `n` (an Inserted let) and its `using` binding `2n` (user-written)
-- must both reach the with-clause.  n, m, 2n and 3n all have type Nat; the
-- equations pin which is which.
f : Nat → Nat
f zero = 0
f n@(suc m) using 2n ← n + n = z
  where
    z : Nat
    z with 2n + n
    ... | 3n = n + 2n + 3n

closed : f 1 ≡ 6
closed = refl

closed₂ : f 2 ≡ 12
closed₂ = refl

-- Without the `using`.
g : Nat → Nat
g zero = 0
g n@(suc m) = z
  where
    z : Nat
    z with m + 0
    ... | zero  = n
    ... | suc k = n + k

g₁ : g 1 ≡ 1
g₁ = refl

g₃ : g 3 ≡ 4
g₃ = refl
