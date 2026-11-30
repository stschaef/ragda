module RejUnifyBlockedWrongIndex where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Vec : Nat → Set where
  []  : Vec zero
  _∷_ : ∀ {n} → Nat → Vec n → Vec (suc n)

-- The meta is solved to zero later; the clause's `x ∷ []` cannot have type
-- Vec zero, which the postponed re-check must find.
mutual
  f : Vec _ → Nat
  f (x ∷ []) = x

  fix : Vec zero → Nat
  fix = f
