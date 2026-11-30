module RejOuterUsing where

open import WLBase

u : Nat × Nat → Nat → Nat
u p n using a , b ← p = helper n
  where
  helper : Nat → Nat
  helper m with zero
  ... | zero  = a
  ... | suc x = b

-- `a` is the first component.
bad : (p : Nat × Nat) (n : Nat) → u p n ≡ snd p
bad p n = refl
