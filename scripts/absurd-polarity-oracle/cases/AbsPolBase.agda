module AbsPolBase where

open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public

data Fin : Nat → Set where
  fz : ∀ {n} → Fin (suc n)
  fs : ∀ {n} → Fin n → Fin (suc n)

-- `k` is never used.  Coverage infers the absurd clause `f k zero ()`.
module M (k : Nat) where
  f : (n : Nat) → Fin n → Nat
  f (suc n) fz     = 0
  f (suc n) (fs i) = suc (f n i)

-- The `Fin` argument is matched only by the inferred absurd clause
-- `g zero ()`.
g : (n : Nat) → Fin n → Nat
g (suc n) _ = 0
