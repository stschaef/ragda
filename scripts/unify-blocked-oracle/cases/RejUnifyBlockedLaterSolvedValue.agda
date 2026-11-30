module RejUnifyBlockedLaterSolvedValue where

open import Agda.Builtin.Equality

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Vec : Nat → Set where
  []  : Vec zero
  _∷_ : ∀ {n} → Nat → Vec n → Vec (suc n)

mutual
  f : Vec _ → Nat
  f (x ∷ []) = x

  fix : Vec (suc zero) → Nat
  fix = f

-- The re-checked clause really computes: f returns the element, not zero.
test : f (suc zero ∷ []) ≡ zero
test = refl
