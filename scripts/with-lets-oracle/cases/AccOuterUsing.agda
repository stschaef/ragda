module AccOuterUsing where

open import WLBase

-- A `using` of the enclosing clause, read from a with-clause of a `where`
-- function.
u : Nat × Nat → Nat → Nat
u p n using a , b ← p = helper n
  where
  helper : Nat → Nat
  helper m with zero
  ... | zero  = a
  ... | suc x = b

u-ok : (p : Nat × Nat) (n : Nat) → u p n ≡ fst p
u-ok p n = refl

-- A `using` of the parent clause itself, across its own `with`
-- (installInheritedLets proper).
w : Nat × Nat → Nat → Nat
w p n using a , b ← p with zero
... | zero  = b + n
... | suc x = a

w-ok : (p : Nat × Nat) (n : Nat) → w p n ≡ snd p + n
w-ok p n = refl
