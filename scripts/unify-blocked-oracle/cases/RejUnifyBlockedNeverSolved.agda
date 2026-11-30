module RejUnifyBlockedNeverSolved where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Vec : Nat → Set where
  []  : Vec zero
  _∷_ : ∀ {n} → Nat → Vec n → Vec (suc n)

-- Nothing solves the index: the definition stays postponed.
f : Vec _ → Nat
f (x ∷ []) = x
