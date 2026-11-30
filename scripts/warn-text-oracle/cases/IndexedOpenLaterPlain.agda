module IndexedOpenLaterPlain where

-- The twin of IndexedOpenLater without --cubical-compatible: no warning.
open import Agda.Builtin.Nat using (Nat)

module N = Agda.Builtin.Nat

data Vec (A : Set) : Nat → Set where
  []  : Vec A N.zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (N.suc n)

tail : ∀ {A n} → Vec A (N.suc n) → Vec A n
tail (x ∷ xs) = xs

open N using (suc)

head : ∀ {A n} → Vec A (suc n) → A
head (x ∷ xs) = x
