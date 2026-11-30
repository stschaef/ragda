module RejDotAsMismatch where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

w : (n : Nat) → Vec Nat n → Nat
w n@.zero (_∷_ {m} x xs) = m
w _ [] = zero
