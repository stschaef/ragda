{-# OPTIONS --guardedness #-}
module RejPLTermGuard where
open import Agda.Builtin.Nat

-- `unbox` is projection-like (principal argument of the data type Box A).
-- Termination/Monad.hs:441: only a *proper* projection preserves
-- guardedness for its principal argument, so the corecursive call under
-- `unbox` is unguarded and `bad` is rejected, although it is productive.
data Box (A : Set) : Set where
  box : A → Box A

unbox : (A : Set) → Box A → A
unbox A (box a) = a

record S : Set where
  coinductive
  field
    h : Nat
    t : S
open S

bad : S
h bad = 0
t bad = unbox S (box bad)
