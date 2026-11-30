{-# OPTIONS --cubical #-}
module AccPiSortReducesAway where

open import Agda.Primitive
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

k : Nat → Level
k _ = lzero

-- The dependency of `Set (k i)` on `i` reduces away under forceNoAbsSort,
-- so `P : Nat → Set`, in `Set₁` (not `Setω`): the second definition checks
-- only if it does.
f : (n : Nat) (P : (i : Nat) → Set (k i)) → Nat
f zero    P = 0
f (suc n) P = 1

T : Set₁
T = (i : Nat) → Set (k i)

_ : f 3 (λ _ → Nat) ≡ 1
_ = refl
